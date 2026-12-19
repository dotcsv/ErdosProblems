# A negative partition relation at the second uncountable cardinal

**DotCSV · 18 December 2026 · Manuscript for independent review**

We propose a negative answer to [Erdős problem 1170](https://www.erdosproblems.com/1170). We construct, in ZFC, a two-colouring of the unordered pairs of ω₂ in which every subset of order type ω₁·ω₁ + ω·ω contains both colours. These operations are ordinal. This one order type is smaller than ω₂, so its failure rules out the simultaneous assertion.

## Reading the proof

1. [English manuscript](solution/paper.pdf) · [LaTeX source](solution/paper.tex). Sections 1–6 give the entire argument. No computational search is required.
2. [Resumen en español](solution/RESUMEN.pdf) · [texto](solution/RESUMEN.md) · [LaTeX](solution/RESUMEN.tex).
3. [Lean 4 instructions and proof map](lean/README.md) · [main theorem](lean/Erdos1170.lean) · [example verification log](lean/verified.txt). The fully expanded statement is `Erdos1170.witness_1170`.

The question concerns **every** order type below ω₂ in a single model. The result does not identify the least impossible order type. Section 7 examines a related polarized statement in [Garti, arXiv:1812.05295v1](https://arxiv.org/pdf/1812.05295v1#page=6). Our comparison concerns the preprint. We did not obtain the full journal text. The main proof is independent of this comparison.

## Reproduction

In the extracted archive, from the directory containing this README, verify the files and run the checks with

```sh
shasum -a 256 -c SHA256SUMS
bash lean/replay.sh --fresh
```

On Linux, `sha256sum -c SHA256SUMS` also works. The build requires Bash, Git, elan and Lean 4.32.0. See [setup instructions](lean/README.md) for dependency downloads and expected output. The proof of the combinatorial negation is formalized. The manuscript explains why the constructions work in ZFC, without encoding the metatheory of ZFC in Lean.

The argument, manuscript and Lean sources were developed for DotCSV using OpenAI Codex (GPT-6), with separate AI reviews. Independent human review and confirmation of priority remain pending.
