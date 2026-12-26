# Generators of the four-loop files

`QED/FourLoop/` was developed in a separate working study by an AI agent and copied here by a script that
changed only file locations and import lines, and removed one line break in `SlopePower.lean`, where a line that
began with a call of the helper function `constant` looked like a forbidden command to the frozen-anchor guard. [provenance.tsv](provenance.tsv) lists, for every module, its
name in the study and the SHA-256 of the original file. The study's own Git history is not public.

Of the 1,588 modules, 278 are generated tables and certificates. These scripts write them:

```bash
python3 scripts/numerics/four_loop/regenerate.py
```

It runs the generators in a temporary directory (about ten seconds, standard library only) and compares the result with
the files in the repository, byte for byte. Lean does not trust the scripts: every table is checked by the
theorems that use it.
