/-
Copyright (c) 2026 Adrian Dunkley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Dunkley
-/
module

public import Attention.Basic

/-!
# Three-point certificates

Averaged over `ψ`, the linearized form on the perturbation `v_i = sin (x_i - ψ)` equals

`harmonic β w x = ∑_{i,j} w_i w_j g_β (x_i - x_j)`,  `g_β (θ) = f_β' (θ) (1 - cos θ)`,

so a negative value of `harmonic` gives an unstable direction (`form_sin_add_form_cos`).

At a stationary configuration every force vanishes, hence so does
`∑_i w_i φ_i · force_i` for any multiplier `φ`. Taking `φ_i = ∑_k w_k K (x_i - x_k)` for a
function `K` of our choice turns `mass · harmonic` into a sum over triples of clusters whose
symmetrized summand is `kernel K β p q r` (`sum_kernel`). If that kernel is at most
`-ε · spread3 p q r` for all triples of points `p q r` (a *three-point certificate*), then
every stationary configuration that is not synchronized is linearly unstable, for any number of
clusters and any positive masses (`unstable_of_certificate`).

`kernel_gap` writes the kernel in the gap variables in which the inequality is checked by
interval arithmetic outside Lean.
-/

@[expose] public section

noncomputable section

namespace Attention

open Real Finset

variable {n : ℕ}

/-- The weight `f_β' (θ) (1 - cos θ)` of the first-harmonic test. -/
def g (β θ : ℝ) : ℝ := f' β θ * (1 - cos θ)

theorem g_neg (β θ : ℝ) : g β (-θ) = g β θ := by simp [g, f'_neg]

/-- The first-harmonic test `T₁`. -/
def harmonic (β : ℝ) (w x : Fin n → ℝ) : ℝ := ∑ i, ∑ j, w i * w j * g β (x i - x j)

/-- The total mass. -/
def mass (w : Fin n → ℝ) : ℝ := ∑ i, w i

/-- `M² - |∑ w_i e^{i x_i}|²`: zero exactly when all clusters sit at the same point. -/
def spread (w x : Fin n → ℝ) : ℝ := ∑ i, ∑ j, w i * w j * (1 - cos (x i - x j))

/-- One ordered triple's contribution. -/
def term (K : ℝ → ℝ) (β p q r : ℝ) : ℝ := g β (p - q) + K (p - r) * f β (p - q)

/-- The three-point kernel: `term` summed over the six orderings of the triple. -/
def kernel (K : ℝ → ℝ) (β p q r : ℝ) : ℝ :=
  term K β p q r + term K β p r q + term K β q p r + term K β q r p + term K β r p q
    + term K β r q p

/-- The spread of a triple of points. -/
def spread3 (p q r : ℝ) : ℝ := (1 - cos (p - q)) + (1 - cos (q - r)) + (1 - cos (r - p))

/-- The two first-harmonic perturbations together give twice `harmonic`. -/
theorem form_sin_add_form_cos (β : ℝ) (w x : Fin n → ℝ) :
    form β w x (fun i => sin (x i)) + form β w x (fun i => cos (x i)) = 2 * harmonic β w x := by
  rw [form, form, harmonic, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h : (sin (x i) - sin (x j)) ^ 2 + (cos (x i) - cos (x j)) ^ 2
      = 2 * (1 - cos (x i - x j)) := by
    rw [cos_sub]
    linear_combination sin_sq_add_cos_sq (x i) + sin_sq_add_cos_sq (x j)
  rw [g]
  linear_combination (w i * w j * f' β (x i - x j)) * h

/-- A triple sum is unchanged by permuting the roles of its three indices. -/
theorem sum_perm (F : Fin n → Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ k, (F i j k + F i k j + F j i k + F j k i + F k i j + F k j i)
      = 6 * ∑ i, ∑ j, ∑ k, F i j k := by
  have s1 : ∑ i, ∑ j, ∑ k, F i k j = ∑ i, ∑ j, ∑ k, F i j k :=
    sum_congr rfl fun i _ => sum_comm
  have s2 : ∑ i, ∑ j, ∑ k, F j i k = ∑ i, ∑ j, ∑ k, F i j k := sum_comm
  have s3 : ∑ i, ∑ j, ∑ k, F j k i = ∑ i, ∑ j, ∑ k, F i j k := by
    calc ∑ i, ∑ j, ∑ k, F j k i = ∑ j, ∑ i, ∑ k, F j k i := sum_comm
      _ = ∑ j, ∑ k, ∑ i, F j k i := sum_congr rfl fun j _ => sum_comm
  have s4 : ∑ i, ∑ j, ∑ k, F k i j = ∑ i, ∑ j, ∑ k, F i j k := by
    calc ∑ i, ∑ j, ∑ k, F k i j = ∑ i, ∑ k, ∑ j, F k i j := sum_congr rfl fun i _ => sum_comm
      _ = ∑ k, ∑ i, ∑ j, F k i j := sum_comm
  have s5 : ∑ i, ∑ j, ∑ k, F k j i = ∑ i, ∑ j, ∑ k, F i j k := by
    calc ∑ i, ∑ j, ∑ k, F k j i = ∑ i, ∑ k, ∑ j, F k j i := sum_congr rfl fun i _ => sum_comm
      _ = ∑ k, ∑ i, ∑ j, F k j i := sum_comm
      _ = ∑ k, ∑ j, ∑ i, F k j i := sum_congr rfl fun k _ => sum_comm
  simp only [sum_add_distrib, s1, s2, s3, s4, s5]
  ring

theorem sum_pair (w : Fin n → ℝ) (A : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ k, w i * w j * w k * A i j = mass w * ∑ i, ∑ j, w i * w j * A i j := by
  have h : ∀ i j, ∑ k, w i * w j * w k * A i j = w i * w j * A i j * mass w := by
    intro i j
    rw [mass, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  simp only [h, ← sum_mul]
  ring

theorem sum_force (K : ℝ → ℝ) (β : ℝ) (w x : Fin n → ℝ) :
    ∑ i, ∑ j, ∑ k, w i * w j * w k * (K (x i - x k) * f β (x i - x j))
      = ∑ i, w i * force β w x i * ∑ k, w k * K (x i - x k) := by
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, force, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  ring

/-- At a stationary configuration the multiplier terms drop out. -/
theorem sum_term {β : ℝ} {w x : Fin n → ℝ} (K : ℝ → ℝ) (hs : IsStationary β w x) :
    ∑ i, ∑ j, ∑ k, w i * w j * w k * term K β (x i) (x j) (x k)
      = mass w * harmonic β w x := by
  have h1 : ∀ i j k, w i * w j * w k * term K β (x i) (x j) (x k)
      = w i * w j * w k * g β (x i - x j)
        + w i * w j * w k * (K (x i - x k) * f β (x i - x j)) := by
    intro i j k
    rw [term]
    ring
  have hA : ∑ i, ∑ j, ∑ k, w i * w j * w k * g β (x i - x j)
      = mass w * ∑ i, ∑ j, w i * w j * g β (x i - x j) :=
    sum_pair w (fun i j => g β (x i - x j))
  have h2 : ∑ i, w i * force β w x i * ∑ k, w k * K (x i - x k) = 0 :=
    sum_eq_zero fun i _ => by rw [hs i]; ring
  simp only [h1, sum_add_distrib]
  rw [hA, sum_force, h2, add_zero, harmonic]

/-- **The three-point identity.** At a stationary configuration, six times `mass · harmonic`
is the sum of the three-point kernel over all triples of clusters. -/
theorem sum_kernel {β : ℝ} {w x : Fin n → ℝ} (K : ℝ → ℝ) (hs : IsStationary β w x) :
    ∑ i, ∑ j, ∑ k, w i * w j * w k * kernel K β (x i) (x j) (x k)
      = 6 * (mass w * harmonic β w x) := by
  have hp : ∑ i, ∑ j, ∑ k,
      (w i * w j * w k * term K β (x i) (x j) (x k)
        + w i * w k * w j * term K β (x i) (x k) (x j)
        + w j * w i * w k * term K β (x j) (x i) (x k)
        + w j * w k * w i * term K β (x j) (x k) (x i)
        + w k * w i * w j * term K β (x k) (x i) (x j)
        + w k * w j * w i * term K β (x k) (x j) (x i))
      = 6 * ∑ i, ∑ j, ∑ k, w i * w j * w k * term K β (x i) (x j) (x k) :=
    sum_perm (fun i j k => w i * w j * w k * term K β (x i) (x j) (x k))
  rw [← sum_term K hs, ← hp]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [kernel]
  ring

theorem sum_spread3 (w x : Fin n → ℝ) :
    ∑ i, ∑ j, ∑ k, w i * w j * w k * spread3 (x i) (x j) (x k)
      = 3 * (mass w * spread w x) := by
  have c : ∀ p q : ℝ, cos (q - p) = cos (p - q) := fun p q => by rw [← cos_neg (p - q), neg_sub]
  have hp : ∑ i, ∑ j, ∑ k,
      (w i * w j * w k * (1 - cos (x i - x j))
        + w i * w k * w j * (1 - cos (x i - x k))
        + w j * w i * w k * (1 - cos (x j - x i))
        + w j * w k * w i * (1 - cos (x j - x k))
        + w k * w i * w j * (1 - cos (x k - x i))
        + w k * w j * w i * (1 - cos (x k - x j)))
      = 6 * ∑ i, ∑ j, ∑ k, w i * w j * w k * (1 - cos (x i - x j)) :=
    sum_perm (fun i j k => w i * w j * w k * (1 - cos (x i - x j)))
  have hA : ∑ i, ∑ j, ∑ k, w i * w j * w k * (1 - cos (x i - x j))
      = mass w * ∑ i, ∑ j, w i * w j * (1 - cos (x i - x j)) :=
    sum_pair w (fun i j => 1 - cos (x i - x j))
  have h2 : 2 * ∑ i, ∑ j, ∑ k, w i * w j * w k * spread3 (x i) (x j) (x k)
      = 6 * (mass w * spread w x) := by
    rw [spread, ← hA, ← hp]
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [spread3, c (x i) (x j), c (x i) (x k), c (x j) (x k)]
    ring
  linarith

/-- **The certificate bound.** If the three-point kernel is at most `-ε · spread3` everywhere,
then `mass · harmonic ≤ -(ε/2) · mass · spread` at every stationary configuration. -/
theorem harmonic_bound {β ε : ℝ} {w x : Fin n → ℝ} {K : ℝ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hs : IsStationary β w x) (hK : ∀ p q r, kernel K β p q r ≤ -ε * spread3 p q r) :
    mass w * harmonic β w x ≤ -(ε / 2) * (mass w * spread w x) := by
  have h1 := sum_kernel K hs
  have h2 := sum_spread3 w x
  have h3 : ∑ i, ∑ j, ∑ k, w i * w j * w k * kernel K β (x i) (x j) (x k)
      ≤ ∑ i, ∑ j, ∑ k, w i * w j * w k * (-ε * spread3 (x i) (x j) (x k)) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (hK _ _ _) (mul_nonneg (mul_nonneg (hw i) (hw j)) (hw k))
  have h4 : ∑ i, ∑ j, ∑ k, w i * w j * w k * (-ε * spread3 (x i) (x j) (x k))
      = -ε * ∑ i, ∑ j, ∑ k, w i * w j * w k * spread3 (x i) (x j) (x k) := by
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    ring
  rw [h1, h4, h2] at h3
  linarith

theorem mass_pos {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (i : Fin n) : 0 < mass w := by
  have h : w i ≤ mass w :=
    single_le_sum (f := w) (fun a _ => (hw a).le) (mem_univ i)
  exact lt_of_lt_of_le (hw i) h

theorem spread_pos {w x : Fin n → ℝ} (hw : ∀ i, 0 < w i) {i j : Fin n}
    (hij : cos (x i - x j) < 1) : 0 < spread w x := by
  have hnn : ∀ a b, 0 ≤ w a * w b * (1 - cos (x a - x b)) := fun a b =>
    mul_nonneg (mul_nonneg (hw a).le (hw b).le) (by linarith [cos_le_one (x a - x b)])
  have h1 : w i * w j * (1 - cos (x i - x j)) ≤ ∑ b, w i * w b * (1 - cos (x i - x b)) :=
    single_le_sum (f := fun b => w i * w b * (1 - cos (x i - x b))) (fun b _ => hnn i b)
      (mem_univ j)
  have h2 : ∑ b, w i * w b * (1 - cos (x i - x b)) ≤ spread w x :=
    single_le_sum (f := fun a => ∑ b, w a * w b * (1 - cos (x a - x b)))
      (fun a _ => sum_nonneg fun b _ => hnn a b) (mem_univ i)
  have h3 : 0 < w i * w j * (1 - cos (x i - x j)) :=
    mul_pos (mul_pos (hw i) (hw j)) (by linarith)
  linarith

/-- With a certificate, `harmonic` is negative at every stationary configuration that is not
synchronized. -/
theorem harmonic_neg {β ε : ℝ} {w x : Fin n → ℝ} {K : ℝ → ℝ} (hw : ∀ i, 0 < w i)
    (hs : IsStationary β w x) (hε : 0 < ε)
    (hK : ∀ p q r, kernel K β p q r ≤ -ε * spread3 p q r) {i j : Fin n}
    (hij : cos (x i - x j) < 1) : harmonic β w x < 0 := by
  have h := harmonic_bound (fun a => (hw a).le) hs hK
  have hm := mass_pos hw i
  have hv := spread_pos hw hij
  have h1 : 0 < ε / 2 * (mass w * spread w x) := by positivity
  by_contra hcon
  have h2 := mul_nonneg hm.le (not_lt.mp hcon)
  linarith

/-- **Certificates give instability.** If `K` is a three-point certificate at `β`, then at every
stationary configuration with two clusters at different points of the circle, one of the two
first-harmonic perturbations is an unstable direction. -/
theorem unstable_of_certificate {β ε : ℝ} {w x : Fin n → ℝ} {K : ℝ → ℝ} (hw : ∀ i, 0 < w i)
    (hs : IsStationary β w x) (hε : 0 < ε)
    (hK : ∀ p q r, kernel K β p q r ≤ -ε * spread3 p q r) {i j : Fin n}
    (hij : cos (x i - x j) < 1) :
    form β w x (fun i => sin (x i)) < 0 ∨ form β w x (fun i => cos (x i)) < 0 := by
  have h := harmonic_neg hw hs hε hK hij
  have h2 := form_sin_add_form_cos β w x
  by_contra hcon
  rcases not_or.mp hcon with ⟨h3, h4⟩
  linarith [not_lt.mp h3, not_lt.mp h4]

/-! ### The strict form -/

theorem sum_neg_of {ι : Type*} [Fintype ι] {F : ι → ℝ} (h : ∀ a, F a ≤ 0) {a : ι}
    (ha : F a < 0) : ∑ b, F b < 0 := by
  have h1 : ∑ b, F b < ∑ _b : ι, (0 : ℝ) :=
    sum_lt_sum (fun b _ => h b) ⟨a, mem_univ a, ha⟩
  simpa using h1

/-- The form in which certificates are checked by interval arithmetic: the kernel is nowhere
positive, and it vanishes only on triples whose points coincide on the circle. -/
theorem harmonic_neg_of_strict {β : ℝ} {w x : Fin n → ℝ} {K : ℝ → ℝ} (hw : ∀ i, 0 < w i)
    (hs : IsStationary β w x) (hK : ∀ p q r, kernel K β p q r ≤ 0)
    (hK0 : ∀ p q r, kernel K β p q r = 0 → cos (p - q) = 1) {i j : Fin n}
    (hij : cos (x i - x j) < 1) : harmonic β w x < 0 := by
  have h1 := sum_kernel K hs
  have hnp : ∀ a b c, w a * w b * w c * kernel K β (x a) (x b) (x c) ≤ 0 := fun a b c =>
    mul_nonpos_iff.mpr (Or.inl ⟨(mul_pos (mul_pos (hw a) (hw b)) (hw c)).le, hK _ _ _⟩)
  have hlt : kernel K β (x i) (x j) (x j) < 0 :=
    lt_of_le_of_ne (hK _ _ _) fun h0 => hij.ne (hK0 _ _ _ h0)
  have hneg : w i * w j * w j * kernel K β (x i) (x j) (x j) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (mul_pos (hw i) (hw j)) (hw j)) hlt
  have t3 : ∑ c, w i * w j * w c * kernel K β (x i) (x j) (x c) < 0 :=
    sum_neg_of (F := fun c => w i * w j * w c * kernel K β (x i) (x j) (x c)) (hnp i j) hneg
  have t2 : ∑ b, ∑ c, w i * w b * w c * kernel K β (x i) (x b) (x c) < 0 :=
    sum_neg_of (F := fun b => ∑ c, w i * w b * w c * kernel K β (x i) (x b) (x c))
      (fun b => sum_nonpos fun c _ => hnp i b c) t3
  have t1 : ∑ a, ∑ b, ∑ c, w a * w b * w c * kernel K β (x a) (x b) (x c) < 0 :=
    sum_neg_of (F := fun a => ∑ b, ∑ c, w a * w b * w c * kernel K β (x a) (x b) (x c))
      (fun a => sum_nonpos fun b _ => sum_nonpos fun c _ => hnp a b c) t2
  rw [h1] at t1
  have hm := mass_pos hw i
  by_contra hcon
  have h2 := mul_nonneg hm.le (not_lt.mp hcon)
  linarith

/-- **Instability from a strict certificate.** -/
theorem unstable_of_strict_certificate {β : ℝ} {w x : Fin n → ℝ} {K : ℝ → ℝ}
    (hw : ∀ i, 0 < w i) (hs : IsStationary β w x) (hK : ∀ p q r, kernel K β p q r ≤ 0)
    (hK0 : ∀ p q r, kernel K β p q r = 0 → cos (p - q) = 1) {i j : Fin n}
    (hij : cos (x i - x j) < 1) :
    form β w x (fun i => sin (x i)) < 0 ∨ form β w x (fun i => cos (x i)) < 0 := by
  have h := harmonic_neg_of_strict hw hs hK hK0 hij
  have h2 := form_sin_add_form_cos β w x
  by_contra hcon
  rcases not_or.mp hcon with ⟨h3, h4⟩
  linarith [not_lt.mp h3, not_lt.mp h4]

/-! ### The kernel in gap variables -/

theorem kernel_translate (K : ℝ → ℝ) (β p q r t : ℝ) :
    kernel K β (p + t) (q + t) (r + t) = kernel K β p q r := by
  simp only [kernel, term, add_sub_add_right_eq_sub]

theorem kernel_swap (K : ℝ → ℝ) (β p q r : ℝ) : kernel K β q p r = kernel K β p q r := by
  unfold kernel
  ring

theorem kernel_rotate (K : ℝ → ℝ) (β p q r : ℝ) : kernel K β q r p = kernel K β p q r := by
  unfold kernel
  ring

/-- For an odd `K`, the kernel of the triple `0, a, a + b` in terms of the gaps `a` and `b`. -/
theorem kernel_gap {K : ℝ → ℝ} (hodd : ∀ t, K (-t) = -K t) (β a b : ℝ) :
    kernel K β 0 a (a + b)
      = 2 * (g β a + g β b + g β (a + b)) - K a * (f β b - f β (a + b))
        - K b * (f β a - f β (a + b)) + K (a + b) * (f β a + f β b) := by
  have e1 : a - (a + b) = -b := by ring
  have e2 : a + b - a = b := by ring
  simp only [kernel, term, zero_sub, sub_zero, e1, e2, f_neg, g_neg, hodd]
  ring

theorem spread3_gap (a b : ℝ) :
    spread3 0 a (a + b) = (1 - cos a) + (1 - cos b) + (1 - cos (a + b)) := by
  have e1 : a - (a + b) = -b := by ring
  simp only [spread3, zero_sub, sub_zero, e1, cos_neg]

end Attention
