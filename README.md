# The Sharp Slicing Conjecture for Symmetric Convex Bodies and Its Entropy Form Stand or Fall Together, Equality Cases Included

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/BFKVP.XRHML  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25697686  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25664165

## Abstract

We prove that Var(X^T M X) ≤ 5.49 tr M² for every isotropic log-concave random vector X in ℝ^n with an even law and every real symmetric n × n matrix M. Letwin proved this bound with the constant 8 for all isotropic log-concave laws, and 8 is attained there by products of centered exponential laws. For even laws the products of symmetric exponential laws show that the constant cannot be smaller than 5. We apply our bound to the slicing problem. Its sharp form for origin-symmetric convex bodies conjectures that the cube has the largest isotropic constant. Its entropy form conjectures that Φ(f) = n log 12 + log det Cov(f) − 2h(f) ≤ 0 for every even log-concave probability density f on ℝ^n, where h is the differential entropy. For every nonuniform f, a normalized power f^t or an explicit even log-concave density in one more dimension has a strictly larger value of Φ. This argument needs a variance constant below 6. We also prove that the geometric inequality in dimension n + 11 alone implies the entropy inequality in dimension n, strictly for nonuniform densities. We construct an origin-symmetric convex body B in ℝ^(n+11) for which Φ(U_B) − Φ(f) is at least an absolute positive constant times (h(f) + log ‖f‖_∞)/n + log(1 + Var(log f(X))), where X has density f and U_B is uniform on B. Consequently the two conjectures, each stated in all dimensions and together with its equality cases, are equivalent. We prove neither of them. For the variance bound we estimate the Stein kernel that is obtained from the optimal transport of the Gaussian measure and the Ornstein–Uhlenbeck resolvent. The main new step tests the transport identity both with the fourth power of the derivative of the transport map and with a mixed matrix polynomial.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_even_log_concave_quadratic_variance/tree/main/lean (checked with `lake comparator` and `nanoda 0.4.32`). All 7 main results of the paper (Theorems 1.1, 1.2, 6.1, and 6.3 and Corollaries 1.3, 1.4, and 6.2) are covered across 7 compared statements in `lean/RegistryChallenge.lean`: 0 proved directly and 7 proved given explicit inputs whose proofs are not formalized in Lean (optimal transport and regular approximation facts of Kipp and Milman, scalar Gaussian calculus, Sobolev density, and either the Barthe–Klartag variance bound for Theorems 1.1–1.2 and Corollaries 1.3–1.4 or generator range density for Theorem 6.1, Corollary 6.2, and Theorem 6.3). The equivalence includes the equality cases and compares the two conjectures over all positive dimensions; neither conjecture is proved here. No new step of this paper is assumed. Four background facts also discussed or proved in the paper are taken from the cited sources. There are no custom Lean axioms. See [`lean/README.md`](lean/README.md) and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) for the exact theorem table, hypotheses, and reproduction instructions.

## Contents

- `paper/even_log_concave_quadratic_variance_v3.pdf`: the paper (v3, 17 pages).
- `paper/even_log_concave_quadratic_variance_v3.tex`: its LaTeX source.
- `lean/`: Lean 4 formalization of the paper's seven main results (see [`lean/README.md`](lean/README.md)).
- `LICENSE`, `NOTICE`, `lean/LICENSES/TauCeti.txt`: licensing terms and third-party notices.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.
- Earlier public files and adapted portions listed by path or revision in `NOTICE` retain their original Apache-2.0 terms (see `NOTICE`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_even_log_concave_quadratic_variance/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_even_log_concave_quadratic_variance/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 18:05:53 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981716** (`2026-12-26 18:31:29 UTC`)
- **`v2-lean`** — [`timestamps/v2-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_even_log_concave_quadratic_variance/blob/main/timestamps/v2-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_even_log_concave_quadratic_variance/blob/main/timestamps/v2-lean/SHA256SUMS.txt) (221 files: lean/) | RFC 3161 (DigiCert): `2026-12-27 20:25:51 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981890** (`2026-12-27 21:45:01 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_even_log_concave_quadratic_variance/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_even_log_concave_quadratic_variance/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 06:29:35 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981802** (`2026-12-27 06:59:39 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_even_log_concave_quadratic_variance/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_even_log_concave_quadratic_variance/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 21:00:32 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981890** (`2026-12-27 21:45:01 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
