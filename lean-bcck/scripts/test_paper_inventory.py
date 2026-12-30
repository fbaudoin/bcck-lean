from pathlib import Path
import tempfile
import unittest
from paper_inventory import import_inventory, module_imports


class PaperInventoryTest(unittest.TestCase):
    def test_only_header_imports(self):
        source = '''/- comment /- nested -/ import BCCK.Fake -/
module
public import BCCK.Real -- trailing comment
import all PAM.Real
/- ignored import BCCK.Fake -/
import Mathlib
#check "import BCCK.Fake"
import BCCK.Fake
'''
        self.assertEqual(module_imports(source), ['BCCK.Real', 'PAM.Real', 'Mathlib'])

    def test_local_closure_and_missing_import(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            b = root / 'lean-bcck/BCCK'
            p = root / 'lean/PAM'
            b.mkdir(parents=True)
            p.mkdir(parents=True)
            (b/'Paper.lean').write_text('module\npublic import BCCK.A\n')
            (b/'A.lean').write_text('module\npublic import PAM.B\n')
            (b/'Unused.lean').write_text('module\n')
            (p/'B.lean').write_text('module\npublic import Mathlib\n')
            inventory = import_inventory(root)
            self.assertEqual(inventory['bcck']['reached_modules'], ['BCCK.A','BCCK.Paper'])
            self.assertEqual(inventory['bcck']['outside_paper_closure'], ['BCCK.Unused'])
            self.assertEqual(inventory['pam']['reached'], 1)
            self.assertEqual(inventory['external_import_roots'], ['Mathlib'])
            (p/'B.lean').unlink()
            with self.assertRaisesRegex(ValueError,'Missing local import'):
                import_inventory(root)


if __name__ == '__main__':
    unittest.main()
