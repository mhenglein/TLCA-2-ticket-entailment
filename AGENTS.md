# TLCA 2 research and publication

## Scope and review

Work only on this project. Keep scratch files, clean builds and logs under
`build/`. Keep source downloads in `sources/`. Exclude these directories,
credentials, caches, third-party copies and other projects from publication.
Preserve work in progress. Check branches, existing writers and open reviews
before integration. Give each path one writer. Use bounded builds on a shared
machine. Report only in this project and its own thread. Do not publish
elsewhere, submit work, contact researchers or change authorship without
separate permission.

Credit prior results. Keep the original B, B′, I, W question distinct from the
extensions. A gap in one argument does not refute a theorem. Verify primary
sources and related work before claiming a gap or priority. Separate checked
statements, paper proofs, examples, conjectures and open questions. Preserve
assumptions, quantifiers, negative results, citations, authorship and the
disclosure of Codex development, internal review and external review status.

Use pinned Lean with bundled Std. No admitted proofs, project axioms, hidden
trust extensions or circular dependencies. Maintain the exact signature and
axiom audits, standalone file, examples and replay evidence. Run
`python3 scripts/verify.py` with fresh outputs. Review changes to expected
results individually. Require independent mathematical and Lean review
before claiming a result. Record limits and corrections. Check the manuscript
against the final formal statements and compare it with the previous edition.

## Permanent manuscript standard

Apply these requirements to every paper, technical companion and appendix.

- Editable LaTeX is authoritative. Use a single-column 11 pt A4 article with
  approximately 3 cm margins, Latin Modern or Computer Modern text and matching
  mathematics, black on white. Use justified, naturally indented paragraphs,
  ordinary spacing, simple page numbers and unobtrusive clickable links.
  Use natural pagination. Avoid forced page layouts, coloured headings,
  decorative boxes, banners, elaborate headers and repeated disclosures.
- Use a conventional title, author, date and abstract. State the main result
  and idea early. Organize the problem, history, notation, proofs, worked
  examples, related work, limits and questions for an expert reader. Keep
  the argument understandable without Lean. Put implementation inventories
  and reproducibility details in a verification section or appendix.
- Use numbered sections and subsections, semantic theorem and proof
  environments, proper mathematical notation, aligned equations and rules,
  automatic labels, cross-references and citations. Prefer standard AMS
  packages, mathtools, microtype, booktabs, hyperref and cleveref as appropriate.
  Use BibTeX or an equivalent LaTeX bibliography. Keep macros simple.
  Avoid report-style layout, textual approximations of formulas and
  presentation or project-management language.
- Keep links to formal declarations pinned to the checked proof revision.
  Preserve stable public paths, especially `paper/ticket-entailment.pdf`.
  The PDF is the primary reading copy. Publish the editable source, all
  required bibliography, figures and styles, matching PDF and a standalone
  LaTeX source archive together. Maintain direct README links, the build
  command, hashes, toolchain and trust information. Retire duplicate formats
  only after preserving unique content and fixing links.
- Compile each manuscript from clean source. Check the log, missing glyphs,
  overflows, references, citations, links and numbering. Render and inspect
  every page including alignment, spacing and page transitions. Obtain
  independent readability and fidelity review. Rebuild the downloaded or
  extracted source and compare PDF bytes. Update evidence after final edits.
- For publication authorized by Marcus, integrate only reviewed project
  files on the public default branch of `mhenglein/TLCA-2-ticket-entailment`.
  Verify the remote commit, tree, public links and asset bytes. Recheck
  branches and unresolved issues. Preserve unmerged work and genuine questions.
  Record the revision, checks and remaining gaps.

## Branch hygiene

Branch from current `origin/main` rather than stacking new branches on top of another unmerged worker branch. Keep branches short and flat: integrate small verified increments onto `main` frequently, or keep pushing consecutive steps of a speculative route to the same branch. If more than 5 unmerged worker branches accumulate, integrate and retire ready branches before opening new ones.

After integration into `main`, verify that the worker branch's HEAD is merged
(or its commits are fully incorporated), then delete the remote branch
immediately (`git push origin --delete <branch>`, or let GitHub delete it on PR
merge). When a stacked chain of branches is integrated or superseded by a newer
tip, retire the intermediate branches too so remote branch counts stay small.
Never delete a branch with unmerged commits or an active, unreleased owner
claim unless its contents have been explicitly archived or superseded.
