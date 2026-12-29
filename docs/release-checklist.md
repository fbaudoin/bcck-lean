# Release procedure

1. Review the current [paper correspondence](paper-review.md) and its stated
   limits. Before changing the manuscript, preserve its coauthors' agreed
   edition; the ledger and hashes refer to that exact edition.
2. Require the `Verify formalization` workflow to pass on the proposed release
   commit. It compiles the full library and principal statements, runs the
   recursive axiom and coverage checks, and builds the manuscript separately.
3. On the verified `main` branch, dispatch the same workflow with
   `prepare_v1_release` enabled. The release job runs **only** after fresh
   successful verification and manuscript compilation of the exact selected
   commit. It creates a GitHub **draft** release for v1.0.0, attaches the
   manuscript, complete evidence archive and checksums, and records the commit.
   No release is published by this workflow. Inspect the draft and assets;
   publish only when the maintainers approve. Do not move an existing tag.
4. [Zenodo GitHub integration](https://zenodo.org/account/settings/github/): link
   the repository under the maintainer's account, then publish the verified
   GitHub release. The repository includes `.zenodo.json` metadata. Confirm
   the deposited version/DOI and that the verification archive is permanently
   accessible; if the integration does not include release assets, include
   them in the deposit. Add the actual DOI to `CITATION.cff`, not a guessed DOI.
5. The revised manuscript should be synchronized to arXiv by the authors
   after their approval. The source directory `paper-revised/` contains the
   exact TeX, bibliography and figure used by the formalization; the original
   arXiv v1 source remains archived. Do not present v1 as the exact formalized
   edition. Update the version link once the revised submission is public.

For local checks, run `bash lean-bcck/scripts/ci.sh`. Regenerate the current
coverage projection after any ledger edit using `python3 -B
lean-bcck/scripts/export_coverage.py --refresh`, review the diff, stage all
changes, then run `python3 check-release.py --refresh` and stage the updated
manifest. Existing tags and released source hashes must remain immutable.
