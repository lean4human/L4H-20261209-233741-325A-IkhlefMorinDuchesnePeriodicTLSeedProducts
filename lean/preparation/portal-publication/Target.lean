import Mathlib

open scoped BigOperators

/-- `[k] = (q^k - q^{-k}) / (q - q^{-1})`. -/
noncomputable def imdQInteger (q : ℂ) (k : ℤ) : ℂ := (q ^ k - q ^ (-k)) / (q - q⁻¹)

/-- `{k} = q^k + q^{-k}`. -/
noncomputable def imdQSum (q : ℂ) (k : ℤ) : ℂ := q ^ k + q ^ (-k)

/-- `α_z = z + z^{-1}`. -/
noncomputable def imdAlpha (z : ℂ) : ℂ := z + z⁻¹

/-- Proposition C.1, (C.3)–(C.4): `X^{(p)}_{p+n}(ω, x, y)` for `n = 0, 1, 2, …`. -/
noncomputable def imdSeedX (q x y w : ℂ) (p : ℕ) : ℕ → ℂ
  | 0 => 1
  | 1 => imdAlpha x + imdAlpha y * imdAlpha w / imdQSum q (p + 1)
  | n + 2 =>
    let k : ℤ := p + n + 1
    (imdAlpha x + imdAlpha (q ^ p) * imdAlpha y * imdAlpha w / (imdQSum q k * imdQSum q (k + 1))) * imdSeedX q x y w p (n + 1) +
      (imdAlpha (q ^ p) ^ 2 - imdQSum q k ^ 2) * (imdAlpha y ^ 2 - imdQSum q k ^ 2) * (imdAlpha w ^ 2 - imdQSum q k ^ 2) /
        ((q - q⁻¹) ^ 2 * imdQInteger q (2 * k - 1) * imdQInteger q (2 * k + 1) * imdQSum q k ^ 2) * imdSeedX q x y w p n

/-- Proposition C.2, (C.24)–(C.25): `σ^{(0)}_{0,n}(w, x, y)`. -/
noncomputable def imdSeedSigma (q x y w : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => imdAlpha x + imdAlpha y * imdAlpha w / imdQSum q 1
  | n + 2 =>
    let k : ℤ := n + 1
    (imdAlpha x + 2 * imdAlpha y * imdAlpha w / (imdQSum q k * imdQSum q (k + 1))) * imdSeedSigma q x y w (n + 1) -
      imdQInteger q k ^ 2 * (imdAlpha y ^ 2 - imdQSum q k ^ 2) * (imdAlpha w ^ 2 - imdQSum q k ^ 2) /
        (imdQInteger q (2 * k + 1) * imdQInteger q (2 * k - 1) * imdQSum q k ^ 2) * imdSeedSigma q x y w n

/-- `(ωx)^{p-m} ∏_{r=-(m-p-1)/2}^{(m-p-1)/2} (x q^{2r} + εω)(ε q^{2r} + xω)`, with `2r = -N+1+2j`,
`N = m - p`. -/
noncomputable def imdSeedProduct (q x w ε : ℂ) (N : ℕ) : ℂ :=
  (w * x) ^ (-(N : ℤ)) * ∏ j ∈ Finset.range N,
    (x * q ^ (-(N : ℤ) + 1 + 2 * j) + ε * w) * (ε * q ^ (-(N : ℤ) + 1 + 2 * j) + x * w)

/-- Conjectures C.1 and C.2 (Ikhlef–Morin-Duchesne): for `q, x, ω ∈ ℂˣ` with `q` not a root of
unity and `ε = ±1`, `X^{(p)}_m(ω, x, εq^m) = (ωx)^{p-m} ∏ (x q^{2r} + εω)(ε q^{2r} + xω)` for
`1 ≤ p ≤ m` (C.5), and `σ^{(0)}_{0,m}(w, x, εq^m) = (wx)^{-m} ∏ (x q^{2r} + εw)(ε q^{2r} + xw)`
for `m ≥ 0` (C.26). -/
def wishpool_target_prop : Prop :=
  ∀ q x w ε : ℂ, q ≠ 0 → x ≠ 0 → w ≠ 0 → (∀ n : ℕ, 1 ≤ n → q ^ n ≠ 1) → (ε = 1 ∨ ε = -1) →
    (∀ p m : ℕ, 1 ≤ p → p ≤ m → imdSeedX q x (ε * q ^ m) w p (m - p) = imdSeedProduct q x w ε (m - p)) ∧
    (∀ m : ℕ, imdSeedSigma q x (ε * q ^ m) w m = imdSeedProduct q x w ε m)
