import P.DerivationEvalQuotient_M88191

open scoped BigOperators
noncomputable section
namespace w_arith.Flat.LieFactorIsomorphism.logarithmic_height_condition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

variable {p : ℕ} [Fact p.Prime] {ι σ 𝒲 : Type} [Fintype σ] {w : ι → ℕ} {g : σ → MvPolynomial ι ℤ} {m : σ → ℕ}
  {o : 𝒲 → σ → ℝ} {D D' E E' : ℝ} {V V' : 𝒲 → ℝ} {x y : NormalizedMomentBounds p 2 ι}

theorem mem_weight_filtration_of_le_6 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    weight_filtration_1 p (fun _ : ι => 2) (padic_matrix_set_transform p) ω γ ≤ weight_filtration_1 p (fun _ : ι => 2) (padic_matrix_set_transform p) ω γ' :=
  fun _ hQ a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

theorem homogeneous_eval_mem_pow {N : Submodule (padic_matrix_set_transform p) (NormalizedMomentBounds p 2 ι)} {F : MvPolynomial (Fin 2) (padic_matrix_set_transform p)} {δ : ℕ}
    (hF : F.IsHomogeneous δ) (hx : x ∈ N) (hy : y ∈ N) : aeval ![x, y] F ∈ N ^ δ := by
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hδ : d 0 + d 1 = δ := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hF (mem_support_iff.1 hd)
  rw [aeval_monomial, ← Algebra.smul_def, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, ← hδ, pow_add]
  exact Submodule.smul_mem _ _ (Submodule.mul_mem_mul (Submodule.pow_mem_pow N hx _) (Submodule.pow_mem_pow N hy _))

theorem one_mem_weight_filtration (ω : ι → ℝ) : (1 : NormalizedMomentBounds p 2 ι) ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) ω 0 := by
  simpa using pow_mem_weight_filtration_4 (zero_mem (weight_filtration_1 p (fun _ : ι => 2) (padic_matrix_set_transform p) ω 0)) 0

theorem constant_weight_filtration_bound (ω : ι → ℝ) (c : ℝ) (δ : ℕ) :
    weight_filtration_1 p (fun _ : ι => 2) (padic_matrix_set_transform p) ω c ^ δ ≤ weight_filtration_1 p (fun _ : ι => 2) (padic_matrix_set_transform p) ω (δ * c) := by
  induction δ with
  | zero => simpa using Submodule.one_le.2 (one_mem_weight_filtration ω)
  | succ δ ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact Submodule.mul_le.2 fun _ h _ h' => mul_mem_weight_filtration_add_2 (ih h) h'

variable (p w g m o) in
def weighted_moment_submodule (D E : ℝ) (V : 𝒲 → ℝ) : Submodule (padic_matrix_set_transform p) (NormalizedMomentBounds p 2 ι) :=
  ⨆ (a : σ → ℕ) (_ : ((∑ s, a s : ℕ) : ℝ) ≤ p * D) (_ : ∀ v, V v * p ≤ ∑ s, a s * o v s),
    Submodule.span (padic_matrix_set_transform p) {∏ s, (symbol p 2 (g s)).coeff 0 ^ a s} *
      (weight_filtration_1 p _ _ 1 D ⊓ weight_filtration_1 p _ _ (fun l => (w l : ℝ)) (E - (∑ s, a s * m s : ℕ) / p))

variable (p w g m o) in
def weighted_moment_submodule_1 (D E : ℝ) (V : 𝒲 → ℝ) : Submodule (padic_matrix_set_transform p) (NormalizedMomentBounds p 2 ι) :=
  weighted_moment_submodule p w g m o (D / p) (E / p) fun v => V v / p

theorem weighted_moment_submodule_le (k : ℕ) : weighted_moment_submodule p w g m o k E V ≤ filtered_moments p w g m o k E V :=
  iSup_le fun a => iSup_le fun ha => iSup_le fun wed_100 =>
    le_iSup_of_le a (le_iSup_of_le (by exact_mod_cast ha) (le_iSup_of_le wed_100 le_rfl))

theorem weighted_moment_mem_mono (hx : x ∈ weighted_moment_submodule p w g m o D E V) (hD : D ≤ D') (hE : E ≤ E') (hV : ∀ v, V' v ≤ V v) :
    x ∈ weighted_moment_submodule p w g m o D' E' V' := by
  refine (show weighted_moment_submodule p w g m o D E V ≤ _ from iSup_le fun a => iSup_le fun ha => iSup_le fun wed_100 => ?_) hx
  refine le_iSup_of_le a (le_iSup_of_le (ha.trans (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg p))) (le_iSup_of_le
    (fun v => (mul_le_mul_of_nonneg_right (hV v) (Nat.cast_nonneg p)).trans (wed_100 v)) ?_))
  exact Submodule.mul_le.2 fun x hx y hy => Submodule.mul_mem_mul hx
    (inf_le_inf (mem_weight_filtration_of_le_6 hD) (mem_weight_filtration_of_le_6 (by linarith)) hy)

theorem weighted_moment_add (hx : x ∈ weighted_moment_submodule p w g m o D E V) (hy : y ∈ weighted_moment_submodule p w g m o D' E' V') :
    x * y ∈ weighted_moment_submodule p w g m o (D + D') (E + E') fun v => V v + V' v := by
  refine (show weighted_moment_submodule p w g m o D E V * weighted_moment_submodule p w g m o D' E' V' ≤ _ from ?_) (Submodule.mul_mem_mul hx hy)
  simp only [weighted_moment_submodule, Submodule.iSup_mul, Submodule.mul_iSup]
  refine iSup_le fun a => iSup_le fun ha => iSup_le fun wed_100 => iSup_le fun a' => iSup_le fun ha' => iSup_le fun hv' => ?_
  refine le_iSup_of_le (a + a') (le_iSup_of_le ?_ (le_iSup_of_le ?_ ?_))
  · simp only [Pi.add_apply, Finset.sum_add_distrib, Nat.cast_add]
    linarith
  · intro v
    simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    linarith [wed_100 v, hv' v]
  · rw [mul_mul_mul_comm, Submodule.span_mul_span, Set.singleton_mul_singleton]
    rw [show (∏ s, (symbol p 2 (g s)).coeff 0 ^ a' s) * (∏ s, (symbol p 2 (g s)).coeff 0 ^ a s) =
      ∏ s, (symbol p 2 (g s)).coeff 0 ^ (a + a') s by
        simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, mul_comm]]
    refine Submodule.mul_le.2 fun x hx y hy => Submodule.mul_mem_mul hx ?_
    refine Submodule.mul_induction_on hy (fun q hq q' hq' => Submodule.mem_inf.2 ⟨mul_mem_weight_filtration_add_2 hq.1 hq'.1, ?_⟩)
      (fun _ _ => Submodule.add_mem _)
    refine mem_weight_filtration_of_le_6 (le_of_eq ?_) (mul_mem_weight_filtration_add_2 hq.2 hq'.2)
    push_cast [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring

theorem mem_zero_weighted_moment_submodule (hD : 0 ≤ D) (h : x ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 D) (h' : x ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) (fun l => (w l : ℝ)) E) :
    x ∈ weighted_moment_submodule p w g m o D E fun _ => 0 := by
  refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by simpa using mul_nonneg (Nat.cast_nonneg p) hD)
    (Submodule.mem_iSup_of_mem (by simp) ?_))
  rw [← one_mul x]
  exact Submodule.mul_mem_mul (Submodule.subset_span (by simp)) ⟨h, by simpa using h'⟩

theorem moment_submodule_pow_le (δ : ℕ) : weighted_moment_submodule p w g m o D E V ^ δ ≤ weighted_moment_submodule p w g m o (δ * D) (δ * E) fun v => δ * V v := by
  induction δ with
  | zero => simpa using Submodule.one_le.2 (mem_zero_weighted_moment_submodule le_rfl (one_mem_weight_filtration _) (one_mem_weight_filtration _))
  | succ δ ih =>
    simp only [pow_succ, Nat.cast_succ, add_one_mul]
    exact Submodule.mul_le.2 fun _ h _ h' => weighted_moment_add (ih h) h'

theorem weighted_moment_submodule_scale (hx : x ∈ weighted_moment_submodule p w g m o D E V) (δ : ℕ) :
    x ^ δ ∈ weighted_moment_submodule p w g m o (δ * D) (δ * E) fun v => δ * V v :=
  moment_submodule_pow_le δ (Submodule.pow_mem_pow _ hx δ)

theorem weighted_moment_submodule_mono (hx : x ∈ weighted_moment_submodule_1 p w g m o D E V) (hD : D ≤ D') (hE : E ≤ E') (hV : ∀ v, V' v ≤ V v) :
    x ∈ weighted_moment_submodule_1 p w g m o D' E' V' :=
  weighted_moment_mem_mono hx (div_le_div_of_nonneg_right hD (Nat.cast_nonneg p)) (div_le_div_of_nonneg_right hE (Nat.cast_nonneg p))
    fun v => div_le_div_of_nonneg_right (hV v) (Nat.cast_nonneg p)

theorem mul_mem_add_filtration (hx : x ∈ weighted_moment_submodule_1 p w g m o D E V) (hy : y ∈ weighted_moment_submodule_1 p w g m o D' E' V') :
    x * y ∈ weighted_moment_submodule_1 p w g m o (D + D') (E + E') fun v => V v + V' v := by
  simpa only [weighted_moment_submodule_1, add_div] using weighted_moment_add hx hy

theorem root_pow_of_dvd (hx : x ∈ weighted_moment_submodule_1 p w g m o D E V) (δ : ℕ) :
    x ^ δ ∈ weighted_moment_submodule_1 p w g m o (δ * D) (δ * E) fun v => δ * V v := by
  simpa only [weighted_moment_submodule_1, mul_div_assoc] using weighted_moment_submodule_scale hx δ

theorem moment_submodule_pow_prime_le : weighted_moment_submodule_1 p w g m o D E V ^ p ≤ weighted_moment_submodule p w g m o D E V := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simpa only [weighted_moment_submodule_1, mul_div_cancel₀ _ hp] using
    moment_submodule_pow_le (p := p) (w := w) (g := g) (m := m) (o := o) (D := D / p) (E := E / p) (V := fun v => V v / p) p

theorem invariant_family_of_coefficient_bounds (hx : x ∈ weighted_moment_submodule_1 p w g m o D E V) : x ^ p ∈ weighted_moment_submodule p w g m o D E V :=
  moment_submodule_pow_prime_le (Submodule.pow_mem_pow _ hx p)

theorem frame_div_pow_mem (s : σ) : (symbol p 2 (g s)).coeff 0 ∈ weighted_moment_submodule_1 p w g m o 1 (m s) fun v => o v s := by
  classical
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine Submodule.mem_iSup_of_mem (Pi.single s 1) (Submodule.mem_iSup_of_mem (by simp [hp])
    (Submodule.mem_iSup_of_mem (fun v => by simp [hp, Pi.single_apply]) ?_))
  rw [← mul_one ((symbol p 2 (g s)).coeff 0)]
  refine Submodule.mul_mem_mul (Submodule.subset_span ?_)
    ⟨mem_weight_filtration_of_le_6 (by positivity) (one_mem_weight_filtration _), mem_weight_filtration_of_le_6 (by simp [Pi.single_apply]) (one_mem_weight_filtration _)⟩
  simp [Pi.single_apply, pow_ite]

theorem symbol_coeff_mem_filtration (ω : ι → ℝ) (l : ι) : (symbol p 2 (X l)).coeff 0 ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) ω (ω l / p) ∧
    (symbol p 2 (X l)).coeff 1 ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) ω (ω l) := by
  have hX : ∀ (v : RelationTerm fun _ : ι => 2) {c : ℝ}, exists_monic_division_degree_bound p v = c → (X v : NormalizedMomentBounds p 2 ι) ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) ω (ω v.1.1 * c) :=
    fun v c h => by simpa using frobenius_pow_mem_weight_filtration (p := p) (ω := ω) (γ := ω v.1.1 * c) v 1 (by rw [h, Nat.cast_one, one_mul])
  have h₀ := hX ⟨(l, 0), by norm_num⟩ (relation_weight_eq_inv_prime _ rfl)
  have h₁ := hX ⟨(l, 1), by norm_num⟩ (relation_degree_eq_one _ rfl)
  rw [mul_one_div] at h₀
  rw [mul_one] at h₁
  rw [symbol_variable_constant_coeff, coeff_one_symbol_variable]
  exact ⟨h₀, h₁⟩

theorem symbol_coeff_mem_moment_submodule (l : ι) : ((symbol p 2 (X l)).coeff 0 ∈ weighted_moment_submodule_1 p w g m o 1 (w l) fun _ => 0) ∧
    (symbol p 2 (X l)).coeff 1 ∈ weighted_moment_submodule p w g m o 1 (w l) fun _ => 0 :=
  ⟨weighted_moment_mem_mono (mem_zero_weighted_moment_submodule (D := 1 / p) (by positivity) (symbol_coeff_mem_filtration 1 l).1 (symbol_coeff_mem_filtration (fun l => (w l : ℝ)) l).1)
      le_rfl le_rfl fun _ => (zero_div _).le,
    mem_zero_weighted_moment_submodule zero_le_one (symbol_coeff_mem_filtration 1 l).2 (symbol_coeff_mem_filtration (fun l => (w l : ℝ)) l).2⟩

theorem coeff_pow_mem_moment_submodule (hs : polynomial_relation_condition_84) (hp : p ≠ 2) {z : WittVector p (NormalizedMomentBounds p 2 ι)}
    (h₀ : z.coeff 0 ∈ weighted_moment_submodule_1 p w g m o 1 E V) (h₁ : z.coeff 1 ∈ weighted_moment_submodule p w g m o 1 E fun _ => 0) (k : ℕ) :
    (z ^ k).coeff 1 ∈ weighted_moment_submodule p w g m o k (k * E) fun v => k * V v - V v := by
  cases k with
  | zero =>
    rw [pow_zero, WittVector.one_coeff_eq_of_pos _ _ _ one_pos]
    exact zero_mem _
  | succ k =>
    rw [coeff_one_pow_1 hs hp, mul_assoc, ← nsmul_eq_mul (k + 1) ((z.coeff 0 ^ p) ^ k * z.coeff 1)]
    refine nsmul_mem (weighted_moment_mem_mono (weighted_moment_add (weighted_moment_submodule_scale (invariant_family_of_coefficient_bounds h₀) k) h₁) ?_ ?_ fun v => ?_) _ <;> push_cast <;> linarith

end w_arith.Flat.LieFactorIsomorphism.logarithmic_height_condition
