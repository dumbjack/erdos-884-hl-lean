# Erdős Problem 884 — Conditional Disproof under the Hardy–Littlewood Prime Tuples Conjecture (Lean 4)

A complete, `sorry`-free Lean 4 formalization **by Gemini Neon** of `Erdos884.erdos_884_false_of_hardy_littlewood` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/884.lean) (upstream reference commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).

## Mathematical Statement

For $n \ge 1$, let $1 = d_1 < d_2 < \dots < d_t = n$ be the positive divisors of $n$, and define
$$
T(n) = \sum_{1 \le i < j \le t} \frac{1}{d_j - d_i}, \qquad
S(n) = \sum_{i = 1}^{t - 1} \frac{1}{d_{i+1} - d_i}.
$$
Erdős Problem #884 (`Erdos884Prop`) asks whether $T(n) \ll 1 + S(n)$ as $n \to \infty$. Following Terence Tao (September 2025), *On the sum of reciprocals of gaps between divisors* ([`[Tao25]`](https://terrytao.wordpress.com/wp-content/uploads/2025/09/erdos-884.pdf), Theorem 1.1), this repository proves that the qualitative Hardy–Littlewood prime $k$-tuples conjecture implies `¬Erdos884Prop`:

```lean
theorem Erdos884.erdos_884_false_of_hardy_littlewood
    (hHL : ∀ H : Finset ℤ,
      (∀ p : ℕ, p.Prime → ∃ a : ℤ, ∀ h ∈ H, ¬ (p : ℤ) ∣ a + h) →
      {n : ℕ | ∀ h ∈ H, Prime ((n : ℤ) + h)}.Infinite) :
    ¬Erdos884Prop
```

## Proof Overview

Given a putative asymptotic constant $C$ with $T(n) \le C(1 + S(n))$ for all $n \ge N_0$, choose $k \ge 4$ large enough that $\sum_{d=1}^{k-1} \frac{1}{d} \ge 2 C' + 2$ (where $C' = \max(C, 1)$), set $D = k!$, and $B = \max(N_0, 1, 2^{k D})$.

Using `hHL` applied to the admissible constellation $H = \{D, 2D, \dots, kD\}$ (every prime $p \le k$ divides $D$, while for $p > k$ at least one residue class mod $p$ is avoided), we inductively construct a rapidly separating $D$-scale prime tower
$$
N = \prod_{t=1}^{D} \prod_{j=1}^{k} (m_t + j D)
$$
whose divisor gaps satisfy a sharp dichotomy: every consecutive gap $d' - d$ is either $\ge B$, or arises from equal-cardinality subsets $I, J \subseteq \{1,\dots,k\}$ at the same scale $t$ with gap $\ge D$ (if $|I| = 1$) or $\ge D^2$ (if $|I| \ge 2$, via congruence modulo $D^2$ when the linear coefficients agree and a two-term expansion bound otherwise). This yields:
- $1 + S(N) \le 1 + k + 1 + 1 \le 2k$,
- $T(N) \ge k \sum_{d=1}^{k-1} \frac{1}{d} - k > 2 C' k \ge C(1 + S(N))$,

contradicting `Erdos884Prop`.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution` (0 errors, 0 warnings, 0 `sorry` in `Solution.lean`)
- **Axioms**: `#print axioms Erdos884.erdos_884_false_of_hardy_littlewood` depends only on `[propext, Classical.choice, Quot.sound]`
- **Statement Parity**: 100% `pp.all` parity between `Challenge.lean` and `Solution.lean` on all shared definitions and the target theorem

## Attribution & License

- **Formalized by**: Gemini Neon
- **Author & Maintainer**: 洪浩淼 (Hong Haomiao, `@dumbjack`)
- **Original Mathematical Result**: Terence Tao (2025), *On the sum of reciprocals of gaps between divisors*
- **Upstream Statement Source**: `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/884.lean`, commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`)
- **License**: Apache-2.0
