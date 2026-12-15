module
public import P.IndexedBasisTerm_M94211

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open Corollaries_1.Curves_1 Finset PowerSeries

namespace kernel_coeff_formula

section Leibniz
variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R] (D : Derivation k R R)

theorem iterate_derivation_sum_1 {α : Type} (s : Finset α) (g : α → R) (n : ℕ) :
    (⇑D)^[n] (∑ a ∈ s, g a) = ∑ a ∈ s, (⇑D)^[n] (g a) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum]

theorem iterate_derivation_mul (n : ℕ) (a b : R) :
    (⇑D)^[n] (a * b) = ∑ weighted_polynomial_degree ∈ antidiagonal n, n.choose weighted_polynomial_degree.1 • ((⇑D)^[weighted_polynomial_degree.1] a * (⇑D)^[weighted_polynomial_degree.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := R) (fun i j => (⇑D)^[i] a * (⇑D)^[j] b) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, Derivation.leibniz, smul_eq_mul,
      smul_add, sum_add_distrib]
    congr 1
    refine sum_congr rfl fun weighted_polynomial_degree hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm, mul_comm]

end Leibniz

section Taylor
variable {k R : Type} [CommRing k] [Field R] [CharZero R] [Algebra k R] (D : Derivation k R R)

def exists_eval_sub_eq_sum (f : R) : PowerSeries R := PowerSeries.mk fun n => ((n.factorial : ℚ)⁻¹) • (⇑D)^[n] f

theorem derivation_series_coeff (f : R) (n : ℕ) : coeff n (exists_eval_sub_eq_sum D f) = ((n.factorial : ℚ)⁻¹) • (⇑D)^[n] f :=
  coeff_mk _ _

theorem taylor_of_derivation_zero {c : R} (hc : D c = 0) : exists_eval_sub_eq_sum D c = C c := by
  ext (_ | n)
  · simp [derivation_series_coeff]
  · simp [derivation_series_coeff, Function.iterate_succ_apply, hc]

theorem evaluation_add_1 (f g : R) : exists_eval_sub_eq_sum D (f + g) = exists_eval_sub_eq_sum D f + exists_eval_sub_eq_sum D g := by
  ext n
  simp [derivation_series_coeff, iterate_map_add, smul_add]

theorem evaluation_mul (f g : R) : exists_eval_sub_eq_sum D (f * g) = exists_eval_sub_eq_sum D f * exists_eval_sub_eq_sum D g := by
  ext n
  rw [coeff_mul, derivation_series_coeff, iterate_derivation_mul, smul_sum]
  refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
  obtain rfl : i + j = n := mem_antidiagonal.1 hij
  have h : ((i + j).choose j : R) * i.factorial * j.factorial = (i + j).factorial := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j
  have hi : (i.factorial : R) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hj : (j.factorial : R) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hc : ((i + j).choose j : R) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_left _ _)).ne'
  simp only [derivation_series_coeff, Rat.smul_def, nsmul_eq_mul, Rat.cast_inv, Rat.cast_natCast]
  rw [Nat.choose_symm_add, ← h]
  field_simp

def coefficient_series_hom : R →+* PowerSeries R where
  toFun := exists_eval_sub_eq_sum D
  map_one' := taylor_of_derivation_zero D D.map_one_eq_zero
  map_mul' := evaluation_mul D
  map_zero' := (taylor_of_derivation_zero D (map_zero D)).trans (map_zero C)
  map_add' := evaluation_add_1 D

end Taylor

section Points
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : Med_100 k K} {ι : Type} [DecidableEq ι]
  {P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)}

theorem iterate_partial_coordinate (p : 𝓑.sta_100 ⊕ ι) (f : K) (n : ℕ) :
    (⇑(P.pd p))^[n] (P.x p f) = P.x p ((⇑𝓑.D)^[n] f) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, P.partial_coordinate, ↓reduceIte]

theorem partial_other_coordinate {p q : 𝓑.sta_100 ⊕ ι} (h : p ≠ q) (f : K) : P.pd p (P.x q f) = 0 := by
  simp [P.partial_coordinate, h]

theorem taylor_series_eq_mk (p : 𝓑.sta_100 ⊕ ι) (f : K) : exists_eval_sub_eq_sum (P.pd p) (P.x p f) = PowerSeries.mk (indexed_basis_term P p f) := by
  ext n
  rw [derivation_series_coeff, coeff_mk, indexed_basis_term, iterate_partial_coordinate]

theorem series_parameter_eq (p : 𝓑.sta_100 ⊕ ι) : PowerSeries.mk (indexed_basis_term P p 𝓑.t) = X + C (P.x p 𝓑.t) := by
  ext (_ | _ | n)
  · simp [indexed_basis_term]
  · simp [indexed_basis_term, 𝓑.derivation_eq]
  · simp [indexed_basis_term, Function.iterate_succ_apply, 𝓑.derivation_eq, coeff_X]

theorem sum_dual_mul_basis [CharZero k] (𝓑 : Med_100 k K) : ∑ l, 𝓑.dual l * 𝓑.ω l = 1 := by
  classical
  open IntermediateField in
  have : CharZero k⟮𝓑.t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮𝓑.t⟯).injective
  have : FiniteDimensional k⟮𝓑.t⟯ K := 𝓑.ω.finiteDimensional_of_finite
  have h_loc_10914 : ∀ (v : K) l, 𝓑.ω.repr v l = Algebra.trace k⟮𝓑.t⟯ K (v * 𝓑.dual l) := by
    intro v l
    conv_rhs => rw [← 𝓑.ω.sum_repr v]
    simp only [sum_mul, map_sum, smul_mul_assoc, LinearMap.map_smul, 𝓑.trace_dual_basis_mul, smul_eq_mul, mul_ite,
      mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  have trace_bound_of_entry_bounds : ∀ y : K, Algebra.trace k⟮𝓑.t⟯ K (y * ∑ l, 𝓑.dual l * 𝓑.ω l) = Algebra.trace k⟮𝓑.t⟯ K y := by
    intro y
    rw [Algebra.trace_eq_matrix_trace 𝓑.ω y, Matrix.trace]
    simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, h_loc_10914, mul_sum, map_sum]
    exact sum_congr rfl fun l _ => by ring_nf
  by_contra eva_108
  have h0 := trace_bound_of_entry_bounds (∑ l, 𝓑.dual l * 𝓑.ω l - 1)⁻¹
  rw [← sub_eq_zero, ← map_sub, ← mul_sub_one, inv_mul_cancel₀ (sub_ne_zero.2 eva_108), ← map_one (algebraMap k⟮𝓑.t⟯ K),
    Algebra.trace_algebraMap, Module.finrank_eq_card_basis 𝓑.ω, nsmul_eq_mul, mul_one] at h0
  exact (Nat.cast_ne_zero.2 (Fintype.card_ne_zero)) h0

end Points

section Series
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : Med_100 k K} {ι : Type} [DecidableEq ι]
  {P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)} {Y : GermEmbedding P}

def integral_polynomial_system_bound (𝒪 : MarkedSubalgebraFamily Y) (p : 𝓑.sta_100 ⊕ ι) (f : Y.E) (F : PowerSeries P.L) : Prop :=
  ∃ h : f ∈ 𝒪.O (𝒪.pt p), 𝒪.exists_etale_chart_auxiliary p ⟨f, h⟩ = F

variable {𝒪 : MarkedSubalgebraFamily Y} {p : 𝓑.sta_100 ⊕ ι} {f g : Y.E} {F G : PowerSeries P.L}

theorem integral_polynomial_system_bound.lift_differential_sum_eq (h : integral_polynomial_system_bound 𝒪 p f F) (n : ℕ) : 𝒪.coeff p n f = coeff n F := by
  obtain ⟨hf, rfl⟩ := h
  simp [MarkedSubalgebraFamily.coeff, hf]

theorem integral_polynomial_system_bound.plane_interpolation_bound (hF : integral_polynomial_system_bound 𝒪 p f F) (hG : integral_polynomial_system_bound 𝒪 p f G) : F = G := by
  obtain ⟨_, rfl⟩ := hF
  obtain ⟨_, rfl⟩ := hG
  rfl

theorem integral_polynomial_system_bound.add (hf : integral_polynomial_system_bound 𝒪 p f F) (hg : integral_polynomial_system_bound 𝒪 p g G) : integral_polynomial_system_bound 𝒪 p (f + g) (F + G) := by
  obtain ⟨hf, rfl⟩ := hf
  obtain ⟨hg, rfl⟩ := hg
  exact ⟨add_mem hf hg, map_add (𝒪.exists_etale_chart_auxiliary p) ⟨f, hf⟩ ⟨g, hg⟩⟩

theorem integral_polynomial_system_bound.fg_adjoin_and_is_transcendence_basis (hf : integral_polynomial_system_bound 𝒪 p f F) (hg : integral_polynomial_system_bound 𝒪 p g G) : integral_polynomial_system_bound 𝒪 p (f - g) (F - G) := by
  obtain ⟨hf, rfl⟩ := hf
  obtain ⟨hg, rfl⟩ := hg
  exact ⟨sub_mem hf hg, map_sub (𝒪.exists_etale_chart_auxiliary p) ⟨f, hf⟩ ⟨g, hg⟩⟩

theorem integral_polynomial_system_bound.mul (hf : integral_polynomial_system_bound 𝒪 p f F) (hg : integral_polynomial_system_bound 𝒪 p g G) : integral_polynomial_system_bound 𝒪 p (f * g) (F * G) := by
  obtain ⟨hf, rfl⟩ := hf
  obtain ⟨hg, rfl⟩ := hg
  exact ⟨mul_mem hf hg, map_mul (𝒪.exists_etale_chart_auxiliary p) ⟨f, hf⟩ ⟨g, hg⟩⟩

theorem integral_polynomial_system_bound.smul (c : P.L) (hf : integral_polynomial_system_bound 𝒪 p f F) : integral_polynomial_system_bound 𝒪 p (c • f) (c • F) := by
  obtain ⟨hf, rfl⟩ := hf
  exact ⟨Subalgebra.smul_mem _ hf c, map_smul (𝒪.exists_etale_chart_auxiliary p) c ⟨f, hf⟩⟩

theorem integral_series_one : integral_polynomial_system_bound 𝒪 p 1 1 := ⟨one_mem _, map_one _⟩

theorem local_expansion_const (c : P.L) : integral_polynomial_system_bound 𝒪 p (algebraMap P.L Y.E c) (C c) :=
  ⟨Subalgebra.algebraMap_mem _ c, ((𝒪.exists_etale_chart_auxiliary p).commutes c).trans (by simp)⟩

theorem integral_polynomial_system_bound.pow (hf : integral_polynomial_system_bound 𝒪 p f F) (N : ℕ) : integral_polynomial_system_bound 𝒪 p (f ^ N) (F ^ N) := by
  induction N with
  | zero => simpa using (integral_series_one : integral_polynomial_system_bound 𝒪 p 1 1)
  | succ N ih => simpa [pow_succ] using ih.mul hf

theorem integral_polynomial_system_bound.pol_100 {α : Type} (s : Finset α) {f : α → Y.E} {F : α → PowerSeries P.L}
    (h : ∀ a ∈ s, integral_polynomial_system_bound 𝒪 p (f a) (F a)) : integral_polynomial_system_bound 𝒪 p (∑ a ∈ s, f a) (∑ a ∈ s, F a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨zero_mem _, map_zero _⟩
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun b hb => h b (mem_insert_of_mem hb))

variable (𝒪 p)

theorem reduction_system_bound : integral_polynomial_system_bound 𝒪 p (Y.exists_bounded_homogeneous_reduction p) X := ⟨𝒪.coord_mem_local_ring p, 𝒪.prime_series_eq_x p⟩

theorem integral_basis_series (l : Fin (𝓑.m + 1)) :
    integral_polynomial_system_bound 𝒪 p (Y.y (𝓑.ω l)) (PowerSeries.mk (indexed_basis_term P p (𝓑.ω l))) :=
  ⟨𝒪.lagrange_basis_coeff_mem p l, by ext n; rw [𝒪.power_series_coeff_eq, coeff_mk, indexed_basis_term]⟩

theorem local_expansion_parameter (q : 𝓑.sta_100 ⊕ ι) :
    integral_polynomial_system_bound 𝒪 p (Y.exists_bounded_homogeneous_reduction q) (X + C (P.x p 𝓑.t - P.x q 𝓑.t)) := by
  have : Y.exists_bounded_homogeneous_reduction q = Y.exists_bounded_homogeneous_reduction p + algebraMap P.L Y.E (P.x p 𝓑.t - P.x q 𝓑.t) := by
    simp only [GermEmbedding.exists_bounded_homogeneous_reduction, map_sub]
    ring
  rw [this]
  exact (reduction_system_bound 𝒪 p).add (local_expansion_const _)

theorem exists_local_inverse_expansion {q : 𝓑.sta_100 ⊕ ι} (h : p ≠ q) :
    ∃ G, integral_polynomial_system_bound 𝒪 p (Y.exists_bounded_homogeneous_reduction q)⁻¹ G ∧ G * (X + C (P.x p 𝓑.t - P.x q 𝓑.t)) = 1 := by
  have hG : integral_polynomial_system_bound 𝒪 p (Y.exists_bounded_homogeneous_reduction q)⁻¹ _ := ⟨𝒪.inv_mem p q h, rfl⟩
  refine ⟨_, hG, ?_⟩
  have h1 := hG.mul (local_expansion_parameter 𝒪 p q)
  rw [inv_mul_cancel₀ (𝒪.homogeneous_reduction_ne_zero_1 q)] at h1
  exact h1.plane_interpolation_bound integral_series_one

variable {𝒪 p}

theorem integral_polynomial_system_bound.residue_approximation_of_unit (h : integral_polynomial_system_bound 𝒪 p f (X * G)) : integral_polynomial_system_bound 𝒪 p (f / Y.exists_bounded_homogeneous_reduction p) G := by
  obtain ⟨hf, hfG⟩ := h
  have hmem := 𝒪.div_mem p ⟨f, hf⟩ (by rw [hfG]; simp)
  have h0 : integral_polynomial_system_bound 𝒪 p (f / Y.exists_bounded_homogeneous_reduction p) (𝒪.exists_etale_chart_auxiliary p ⟨_, hmem⟩) := ⟨hmem, rfl⟩
  have h1 := h0.mul (reduction_system_bound 𝒪 p)
  rw [div_mul_cancel₀ _ (𝒪.homogeneous_reduction_ne_zero_1 p)] at h1
  refine ⟨hmem, mul_right_cancel₀ (X_ne_zero (R := P.L)) ?_⟩
  rw [(h1.plane_interpolation_bound ⟨hf, hfG⟩), mul_comm]

theorem integral_polynomial_system_bound.local_inverse_pow_expansion : ∀ (N : ℕ) {G : PowerSeries P.L}, integral_polynomial_system_bound 𝒪 p f (X ^ N * G) →
    integral_polynomial_system_bound 𝒪 p (f / Y.exists_bounded_homogeneous_reduction p ^ N) G
  | 0, _, h => by simpa using h
  | N + 1, G, h => by
    have := (integral_polynomial_system_bound.local_inverse_pow_expansion N (G := X * G) (by rwa [← mul_assoc, ← pow_succ])).residue_approximation_of_unit
    rwa [div_div, ← pow_succ] at this

end Series

section PolynomialDegree_8
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : Med_100 k K} {ι : Type} [DecidableEq ι]
  {P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)} {Y : GermEmbedding P}

theorem coordinate_derivative_scalar_product (j : 𝓑.sta_100 ⊕ ι) (c : P.L) {g : Y.E} (hg : Y.pd j g = 0) : Y.pd j (c • g) = P.pd j c • g := by
  rw [Algebra.smul_def, Derivation.leibniz, hg, smul_zero, zero_add, Y.pd_algebra_map, smul_eq_mul, Algebra.smul_def,
    mul_comm]

theorem iterate_partial_smul_of_partial_eq_zero (j : 𝓑.sta_100 ⊕ ι) (c : P.L) {g : Y.E} (hg : Y.pd j g = 0) (n : ℕ) :
    (⇑(Y.pd j))^[n] (c • g) = ((⇑(P.pd j))^[n] c) • g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, coordinate_derivative_scalar_product j _ hg, Function.iterate_succ_apply']

theorem partial_local_parameter (j p : 𝓑.sta_100 ⊕ ι) : Y.pd j (Y.exists_bounded_homogeneous_reduction p) = -algebraMap P.L Y.E (P.pd j (P.x p 𝓑.t)) := by
  rw [GermEmbedding.exists_bounded_homogeneous_reduction, map_sub, Y.partial_y_eq_zero, Y.pd_algebra_map, zero_sub]

theorem iterate_deriv_inv_parameter {j p : 𝓑.sta_100 ⊕ ι} (h : Y.pd j (Y.exists_bounded_homogeneous_reduction p) = -1) (s : ℕ) :
    (⇑(Y.pd j))^[s] (Y.exists_bounded_homogeneous_reduction p)⁻¹ = s.factorial • (Y.exists_bounded_homogeneous_reduction p)⁻¹ ^ (s + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, map_nsmul, Derivation.leibniz_pow, Derivation.leibniz_inv, h]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
    push_cast
    ring

theorem partial_kernel_zero (l : ι) (q : 𝓑.sta_100) : Y.pd (.inr l) (Y.kernel (.inl q)) = 0 := by
  have eva_108 : (Sum.inr l : 𝓑.sta_100 ⊕ ι) ≠ .inl q := Sum.inr_ne_inl
  rw [GermEmbedding.kernel, Derivation.leibniz_div, map_sum, partial_local_parameter, partial_other_coordinate eva_108]
  simp [coordinate_derivative_scalar_product _ _ (Y.partial_y_eq_zero _ _), partial_other_coordinate eva_108]

theorem pole_eq_reduction_inv (l : ι) (n : ℕ) : Y.coordinate_pow_mem_of_homogeneous_system l n = ∑ l', ∑ r ∈ range (n + 1), indexed_basis_term P (.inr l) (𝓑.dual l') r •
    (Y.y (𝓑.ω l') * (Y.exists_bounded_homogeneous_reduction (.inr l))⁻¹ ^ (n - r + 1)) - ∑ j, standard_monomial_value P l n j • Y.kernel (.inl j) := by
  have hD : Y.pd (.inr l) (Y.exists_bounded_homogeneous_reduction (.inr l)) = -1 := by
    rw [partial_local_parameter, P.partial_coordinate]
    simp [𝓑.derivation_eq]
  have hA : ∀ r, (⇑(Y.pd (.inr l)))^[r] (∑ l', P.x (.inr l) (𝓑.dual l') • Y.y (𝓑.ω l')) =
      ∑ l', P.x (.inr l) ((⇑𝓑.D)^[r] (𝓑.dual l')) • Y.y (𝓑.ω l') := fun r => by
    rw [iterate_derivation_sum_1]
    exact sum_congr rfl fun l' _ => by rw [iterate_partial_smul_of_partial_eq_zero _ _ (Y.partial_y_eq_zero _ _), iterate_partial_coordinate]
  rw [GermEmbedding.coordinate_pow_mem_of_homogeneous_system, iterate_map_sub, iterate_derivation_sum_1, GermEmbedding.kernel, div_eq_mul_inv, iterate_derivation_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, smul_sub]
  simp only [hA, iterate_deriv_inv_parameter hD, iterate_partial_smul_of_partial_eq_zero _ _ (partial_kernel_zero l _)]
  congr 1
  · simp only [sum_mul, smul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun l' _ => sum_congr rfl fun r hr => ?_
    have hr : r ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hr)
    have h : (n.choose r : Y.E) * r.factorial * (n - r).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hr
    have h1 : (r.factorial : Y.E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h2 : ((n - r).factorial : Y.E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h3 : (n.choose r : Y.E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hr).ne'
    simp only [indexed_basis_term, Algebra.smul_def, map_mul, map_inv₀, map_natCast, eq_natCast]
    rw [← h]
    field_simp
  · rw [smul_sum]
    exact sum_congr rfl fun j _ => by rw [standard_monomial_value, smul_assoc]

end PolynomialDegree_8

section Expansion
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : Med_100 k K} {ι : Type} [DecidableEq ι]
  {P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)} {Y : GermEmbedding P}

theorem inv_linear_pow_series {δ : P.L} {G : PowerSeries P.L} (hG : G * (X + C δ) = 1) (N : ℕ) :
    G ^ (N + 1) = PowerSeries.mk (auxiliary_power_term P δ (N + 1)) := by
  have hδ : δ ≠ 0 := by
    rintro rfl
    have := congrArg constantCoeff hG
    simp at this
  have h0 := congrArg (rescale (-δ⁻¹)) (mk_add_choose_mul_one_sub_pow_eq_one (S := P.L) (d := N))
  rw [map_mul, map_pow, map_sub, map_one, rescale_X] at h0
  have hH : PowerSeries.mk (auxiliary_power_term P δ (N + 1)) =
      C (δ⁻¹ ^ (N + 1)) * rescale (-δ⁻¹) (PowerSeries.mk fun b => ((N + b).choose N : P.L)) := by
    ext b
    rw [coeff_mk, coeff_C_mul, coeff_rescale, coeff_mk, auxiliary_power_term, Nat.choose_symm_add,
      show N + 1 + b - 1 = N + b by omega]
    ring
  have hX : (X + C δ) ^ (N + 1) = C (δ ^ (N + 1)) * (1 - C (-δ⁻¹) * X) ^ (N + 1) := by
    rw [map_pow, ← mul_pow, mul_sub, mul_one, ← mul_assoc, ← map_mul, mul_neg, mul_inv_cancel₀ hδ, map_neg,
      map_one]
    ring
  have h_cont_93 : PowerSeries.mk (auxiliary_power_term P δ (N + 1)) * (X + C δ) ^ (N + 1) = 1 := by
    rw [hH, hX, mul_mul_mul_comm, ← map_mul, ← mul_pow, inv_mul_cancel₀ hδ, one_pow, map_one, one_mul, h0]
  calc G ^ (N + 1) = G ^ (N + 1) * (PowerSeries.mk (auxiliary_power_term P δ (N + 1)) * (X + C δ) ^ (N + 1)) := by
        rw [h_cont_93, mul_one]
    _ = PowerSeries.mk (auxiliary_power_term P δ (N + 1)) * (G * (X + C δ)) ^ (N + 1) := by rw [mul_pow]; ring
    _ = PowerSeries.mk (auxiliary_power_term P δ (N + 1)) := by rw [hG, one_pow, mul_one]

theorem kernel_partial_expansion_bound (𝒪 : MarkedSubalgebraFamily Y) (i : ι) (q : 𝓑.sta_100) :
    integral_polynomial_system_bound 𝒪 (.inr i) (Y.kernel (.inl q)) (exists_eval_sub_eq_sum (P.pd (.inr i)) (standard_monomial_value_1 P i q)) := by
  have eva_108 : (Sum.inr i : 𝓑.sta_100 ⊕ ι) ≠ .inl q := Sum.inr_ne_inl
  obtain ⟨G, hG, hGX⟩ := exists_local_inverse_expansion 𝒪 (.inr i) eva_108
  have hδ : P.x (.inr i) 𝓑.t - P.x (.inl q) 𝓑.t ≠ 0 := by
    intro h
    have := congrArg constantCoeff hGX
    simp [h] at this
  have hk := (integral_polynomial_system_bound.pol_100 univ fun l _ =>
    (integral_basis_series 𝒪 (.inr i) l).smul (P.x (.inl q) (𝓑.dual l))).mul hG
  rw [← div_eq_mul_inv, ← GermEmbedding.kernel] at hk
  convert hk using 1
  have hc : ∀ f, exists_eval_sub_eq_sum (P.pd (.inr i)) (P.x (.inl q) f) = C (P.x (.inl q) f) :=
    fun f => taylor_of_derivation_zero _ (partial_other_coordinate eva_108 f)
  have height_bound_prod : exists_eval_sub_eq_sum (P.pd (.inr i)) (standard_monomial_value_1 P i q) * (X + C (P.x (.inr i) 𝓑.t - P.x (.inl q) 𝓑.t)) =
      ∑ l, P.x (.inl q) (𝓑.dual l) • PowerSeries.mk (indexed_basis_term P (.inr i) (𝓑.ω l)) := by
    have e1 := map_mul (coefficient_series_hom (P.pd (.inr i))) (standard_monomial_value_1 P i q) (P.x (.inr i) 𝓑.t - P.x (.inl q) 𝓑.t)
    rw [standard_monomial_value_1, div_mul_cancel₀ _ hδ, map_sum, map_sub] at e1
    simp only [map_mul] at e1
    change _ = exists_eval_sub_eq_sum _ _ * (exists_eval_sub_eq_sum _ _ - exists_eval_sub_eq_sum _ _) at e1
    rw [hc, taylor_series_eq_mk, series_parameter_eq] at e1
    rw [← standard_monomial_value_1] at e1
    rw [map_sub, ← add_sub_assoc, ← e1]
    refine sum_congr rfl fun l _ => ?_
    change exists_eval_sub_eq_sum _ _ * exists_eval_sub_eq_sum _ _ = _
    rw [hc, taylor_series_eq_mk, smul_eq_C_mul]
  calc exists_eval_sub_eq_sum (P.pd (.inr i)) (standard_monomial_value_1 P i q)
      = exists_eval_sub_eq_sum (P.pd (.inr i)) (standard_monomial_value_1 P i q) * ((X + C (P.x (.inr i) 𝓑.t - P.x (.inl q) 𝓑.t)) * G) := by
        rw [mul_comm _ G, hGX, mul_one]
    _ = _ := by rw [← mul_assoc, height_bound_prod]

end Expansion

section analytic_regularity_hypothesis_2
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : Med_100 k K} {ι : Type}
  [DecidableEq ι] {P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)} {Y : GermEmbedding P}

theorem kernel_coeff_formula_at_point (𝒪 : MarkedSubalgebraFamily Y) {l i : ι} (hli : l ≠ i) (n j : ℕ) :
    𝒪.coeff (.inr i) j (Y.indexed_field_coefficient l n i) = coordinate_jet_entry P l n i j := by
  have eva_108 : (Sum.inr i : 𝓑.sta_100 ⊕ ι) ≠ .inr l := fun h => hli (Sum.inr_injective h).symm
  obtain ⟨G, hG, hGX⟩ := exists_local_inverse_expansion 𝒪 (.inr i) eva_108
  have hs := (integral_polynomial_system_bound.pol_100 univ fun l' _ => integral_polynomial_system_bound.pol_100 (range (n + 1)) fun r _ =>
      ((integral_basis_series 𝒪 (.inr i) l').mul (hG.pow (n - r + 1))).smul
        (indexed_basis_term P (.inr l) (𝓑.dual l') r)).fg_adjoin_and_is_transcendence_basis
    (integral_polynomial_system_bound.pol_100 univ fun q _ => (kernel_partial_expansion_bound 𝒪 i q).smul (standard_monomial_value P l n q))
  rw [← pole_eq_reduction_inv] at hs
  simp only [GermEmbedding.indexed_field_coefficient, hli, ↓reduceIte, sub_zero, hs.lift_differential_sum_eq, coordinate_jet_entry]
  simp only [map_sub, map_sum, coeff_smul, smul_eq_mul, derivation_series_coeff, inv_linear_pow_series hGX, coeff_mul,
    coeff_mk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem diagonal_kernel_coeff_formula [CharZero k] (𝒪 : MarkedSubalgebraFamily Y) (i : ι) (n j : ℕ) :
    𝒪.coeff (.inr i) j (Y.indexed_field_coefficient i n i) = coordinate_jet_entry P i n i j := by
  have hπ : Y.exists_bounded_homogeneous_reduction (.inr i) ≠ 0 := 𝒪.homogeneous_reduction_ne_zero_1 _
  set T := fun f => PowerSeries.mk (indexed_basis_term P (.inr i) f) with hT
  set Q := ∑ q, standard_monomial_value P i n q • (X ^ (n + 1) * exists_eval_sub_eq_sum (P.pd (.inr i)) (standard_monomial_value_1 P i q)) with hQ
  set F := (∑ l', ∑ r ∈ range (n + 1), indexed_basis_term P (.inr i) (𝓑.dual l') r • (T (𝓑.ω l') * X ^ r)) - Q - 1
    with hF
  have hs : integral_polynomial_system_bound 𝒪 (.inr i) (Y.exists_bounded_homogeneous_reduction (.inr i) ^ (n + 1) * Y.indexed_field_coefficient i n i) F := by
    have h := ((integral_polynomial_system_bound.pol_100 univ fun l' _ => integral_polynomial_system_bound.pol_100 (range (n + 1)) fun r _ =>
      ((integral_basis_series 𝒪 (.inr i) l').mul ((reduction_system_bound 𝒪 (.inr i)).pow r)).smul
        (indexed_basis_term P (.inr i) (𝓑.dual l') r)).fg_adjoin_and_is_transcendence_basis
      (integral_polynomial_system_bound.pol_100 univ fun q _ => (((reduction_system_bound 𝒪 (.inr i)).pow (n + 1)).mul
        (kernel_partial_expansion_bound 𝒪 i q)).smul (standard_monomial_value P i n q))).fg_adjoin_and_is_transcendence_basis integral_series_one
    convert h using 1
    simp only [GermEmbedding.indexed_field_coefficient, ↓reduceIte, pole_eq_reduction_inv, mul_sub, mul_sum, mul_smul_comm]
    congr 1
    · congr 1
      refine sum_congr rfl fun l' _ => sum_congr rfl fun r hr => ?_
      have hr : r ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hr)
      rw [show n + 1 = r + (n - r + 1) by omega, pow_add, inv_pow]
      field_simp
    · rw [← mul_pow, mul_inv_cancel₀ hπ, one_pow]
  have h_loc_16134 : ∀ l', X ^ (n + 1) ∣ T (𝓑.dual l') -
      ∑ r ∈ range (n + 1), C (indexed_basis_term P (.inr i) (𝓑.dual l') r) * X ^ r := by
    intro l'
    rw [X_pow_dvd_iff]
    intro m hm
    simp [hT, mem_range.2 hm]
  have bounded_field_representation_one : ∑ l', T (𝓑.dual l') * T (𝓑.ω l') = 1 := by
    have e := congrArg (coefficient_series_hom (P.pd (.inr i)) ∘ P.x (.inr i)) (sum_dual_mul_basis 𝓑)
    simp only [Function.comp_apply, map_sum, map_mul, map_one] at e
    rw [← e]
    exact sum_congr rfl fun l' _ => by simp only [hT]; rw [← taylor_series_eq_mk, ← taylor_series_eq_mk]; rfl
  have hdvd : X ^ (n + 1) ∣ F := by
    have e : F = ∑ l', (∑ r ∈ range (n + 1), C (indexed_basis_term P (.inr i) (𝓑.dual l') r) * X ^ r -
        T (𝓑.dual l')) * T (𝓑.ω l') - Q := by
      simp only [hF, sub_mul, sum_sub_distrib, bounded_field_representation_one, sum_mul]
      rw [sub_right_comm]
      congr 2
      exact sum_congr rfl fun l' _ => sum_congr rfl fun r _ => by rw [smul_eq_C_mul]; ring
    rw [e]
    refine dvd_sub (dvd_sum fun l' _ => dvd_mul_of_dvd_left ?_ _) (dvd_sum fun q _ => ?_)
    · rw [← dvd_neg, neg_sub]
      exact h_loc_16134 l'
    · rw [smul_eq_C_mul]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨F', hF'⟩ := hdvd
  have h := (hF' ▸ hs).local_inverse_pow_expansion (n + 1)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hπ)] at h
  rw [h.lift_differential_sum_eq, ← coeff_X_pow_mul F' (n + 1) j, ← hF', hF, hQ, coordinate_jet_entry]
  simp only [↓reduceIte, map_sub, map_sum, coeff_smul, smul_eq_mul, coeff_X_pow_mul, derivation_series_coeff, coeff_one,
    hT, coeff_mul_X_pow', coeff_mk]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero]
  congr 1
  refine sum_congr rfl fun l' _ => sum_congr rfl fun r hr => ?_
  have hr : r ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hr)
  have hle : r ≤ j + (n + 1) := by omega
  simp only [hle, ↓reduceIte, show j + (n + 1) - r = j + n + 1 - r by omega]

end analytic_regularity_hypothesis_2

end kernel_coeff_formula

open kernel_coeff_formula in
theorem kernel_coeff_formula_holds : kernel_coeff_formula := by
  intro k K _ _ _ _ 𝓑 ι _ P Y 𝒪 l n i j
  by_cases h : l = i
  · subst h
    exact diagonal_kernel_coeff_formula 𝒪 l n j
  · exact kernel_coeff_formula_at_point 𝒪 h n j

end w_arith.tower_pairing_criterion
