import copy
from pathlib import Path
import tempfile
import unittest

from revised_verification import (BIBLIOGRAPHY, MANUSCRIPT, sha256, span_hash,
                                  verify_audit, verify_revised)


def require(name, condition, detail):
    if not condition:
        raise ValueError(f'{name}: {detail}')


class RevisedVerificationTest(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.manuscript = self.root / MANUSCRIPT
        self.manuscript.parent.mkdir()
        self.manuscript.write_text('Opening\n\\label{thm:example} Theorem\nProof\n')
        bibliography = self.root / BIBLIOGRAPHY
        bibliography.write_text('Bibliography\n')
        digest = sha256(self.manuscript)
        self.id = 'BCCK-P001R-01'
        self.atom = {
            'id': self.id,
            'verification_status': 'pending',
            'source_occurrences': [{
                'source_file': MANUSCRIPT,
                'paragraph': 'P001R',
                'revised_source': {'file': MANUSCRIPT, 'sha256': digest, 'start_line': 2,
                                   'end_line': 3, 'text_unchanged': False,
                                   'span_sha256': span_hash(self.manuscript.read_text().splitlines(), 2, 3)},
            }],
            'lean_declarations': [],
            'candidate_lean_binding': {'declarations': ['BCCK.Example.proof']},
        }
        self.atoms = {self.id: self.atom}
        self.inventory = {
            'revised_reindex': {'file': MANUSCRIPT, 'revised_sha256': digest,
                                'bibliography_sha256': sha256(bibliography),
                                'labels': {'thm:example': {'line': 2, 'atom_ids': [self.id]}}},
            'revised_paragraph_to_atoms': {'P001R': [self.id]},
        }
        self.audit = ('BCCK_DECLARATION BCCK.Example.proof OWNER BCCK.Example AXIOMS [propext]\n'
                      'BCCK_DECLARATION_COUNT 1\n')

    def verify_source(self, original_lines=(), original_paragraphs=None):
        return verify_revised(self.root, self.inventory, self.atoms, original_lines,
                              original_paragraphs or {}, require)

    def test_valid_fixture_passes(self):
        self.assertEqual(self.verify_source(), {self.id: 'pending'})
        self.assertEqual(len(verify_audit(self.audit, self.atoms, require)), 1)

    def test_changed_revised_tex_is_rejected(self):
        self.manuscript.write_text(self.manuscript.read_text() + '% Changed revision\n')
        with self.assertRaisesRegex(ValueError, 'revised-manuscript-hash'):
            self.verify_source()

    def test_out_of_range_locator_is_rejected(self):
        self.atom['source_occurrences'][0]['revised_source']['end_line'] = 999
        with self.assertRaisesRegex(ValueError, 'revised-location-'):
            self.verify_source()

    def test_in_range_locator_that_no_longer_selects_its_text_is_rejected(self):
        self.atom['source_occurrences'][0]['revised_source']['start_line'] = 1
        with self.assertRaisesRegex(ValueError, 'revised-span-'):
            self.verify_source()

    def test_live_assertion_cannot_be_excluded_or_superseded(self):
        for status, check in [('excluded', 'revised-exclusion-'), ('superseded', 'revised-supersession-')]:
            with self.subTest(status=status):
                self.atom['revised_review'] = {'status': status}
                with self.assertRaisesRegex(ValueError, check):
                    self.verify_source()

    def test_changed_text_cannot_inherit_original_verification(self):
        occurrence = self.atom['source_occurrences'][0]
        del occurrence['source_file']
        occurrence.update({'paragraph': 'P001', 'start_line': 1, 'end_line': 2})
        occurrence['revised_source']['text_unchanged'] = True
        self.atom['verification_status'] = 'verified-narrow-source-atom'
        with self.assertRaisesRegex(ValueError, 'revised-correspondence-'):
            self.verify_source(['\\label{thm:example} A weaker theorem', 'Proof'], {'P001': (1, 2)})

    def test_nonexistent_declaration_in_each_evidence_field_is_rejected(self):
        for field in ('partial_lean_evidence', 'candidate_lean_binding',
                      'superseded_in_revised_source', 'revised_review'):
            with self.subTest(field=field):
                modified = copy.deepcopy(self.atoms)
                modified[self.id][field] = {'declarations': ['BCCK.Example.missing']}
                with self.assertRaisesRegex(ValueError, 'audited-binding-.*missing'):
                    verify_audit(self.audit, modified, require)


if __name__ == '__main__':
    unittest.main()
