module
public import P.IntermediateFieldPolynomialCondition_M53106

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion.curve_field_generation
open Polynomial IntermediateField
open Corollaries_1.Curves_1 (plane_parametrization_condition Med_100)

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : Med_100 k K)

theorem finite_dimensional_of_algebraic_subextension : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω

theorem trace_base_mul (c : k⟮𝓑.t⟯) (y : K) :
    Algebra.trace k⟮𝓑.t⟯ K ((c : K) * y) = c * Algebra.trace k⟮𝓑.t⟯ K y := by
  rw [← IntermediateField.algebraMap_apply, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]

theorem trace_mul_dual (x : K) (l : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (x * 𝓑.dual l) = 𝓑.ω.repr x l := by
  conv_lhs => rw [← 𝓑.ω.sum_repr x]
  rw [Finset.sum_mul, map_sum]
  simp only [smul_mul_assoc, LinearMap.map_smul, 𝓑.trace_dual_basis_mul, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp

theorem trace_one_ne_zero [CharZero k] : Algebra.trace k⟮𝓑.t⟯ K 1 ≠ 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := finite_dimensional_of_algebraic_subextension 𝓑
  rw [← map_one (algebraMap k⟮𝓑.t⟯ K), Algebra.trace_algebraMap, nsmul_eq_mul, mul_one]
  intro h
  have h' : ((Module.finrank k⟮𝓑.t⟯ K : k⟮𝓑.t⟯) : K) = 0 := by rw [h]; rfl
  push_cast at h'
  exact (Nat.cast_ne_zero.mpr Module.finrank_pos.ne') h'

theorem eq_zero_of_trace_mul_basis_eq_zero [CharZero k] {y : K} (h : ∀ a, Algebra.trace k⟮𝓑.t⟯ K (y * 𝓑.ω a) = 0) : y = 0 := by
  have szp_100 : (Algebra.trace k⟮𝓑.t⟯ K).comp (LinearMap.mulLeft k⟮𝓑.t⟯ y) = 0 :=
    𝓑.ω.ext fun a => by simpa using h a
  by_contra hy
  have := LinearMap.congr_fun szp_100 y⁻¹
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_inv_cancel₀ hy, LinearMap.zero_apply] at this
  exact trace_one_ne_zero 𝓑 this

theorem cone_opposite_map_estimate [CharZero k] (x : K) :
    x = ∑ b, (Algebra.trace k⟮𝓑.t⟯ K (x * 𝓑.ω b) : K) * 𝓑.dual b := by
  rw [← sub_eq_zero]
  refine eq_zero_of_trace_mul_basis_eq_zero 𝓑 fun a => ?_
  have h_loc_5629 : ∀ b, Algebra.trace k⟮𝓑.t⟯ K ((Algebra.trace k⟮𝓑.t⟯ K (x * 𝓑.ω b) : K) * 𝓑.dual b * 𝓑.ω a) =
      Algebra.trace k⟮𝓑.t⟯ K (x * 𝓑.ω b) * if a = b then 1 else 0 := fun b => by
    rw [mul_assoc, trace_base_mul, mul_comm (𝓑.dual b), 𝓑.trace_dual_basis_mul]
  simp [sub_mul, Finset.sum_mul, h_loc_5629]

theorem exists_trace_polynomial_degree_lt {x : K} (hx : x ∈ Submodule.span k (Set.range 𝓑.s)) (b : Fin (𝓑.m + 1)) :
    ∃ q ∈ degreeLT k (𝓑.d b - 1), (Algebra.trace k⟮𝓑.t⟯ K (x * 𝓑.ω b) : K) = aeval 𝓑.t q := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨l, j⟩, rfl⟩ := hy
    refine ⟨if l = b then X ^ (j : ℕ) else 0, ?_, ?_⟩
    · split_ifs with h
      · subst h
        rw [mem_degreeLT, degree_X_pow]
        exact_mod_cast j.2
      · exact Submodule.zero_mem _
    · have hy : 𝓑.s ⟨l, j⟩ * 𝓑.ω b =
          ((AdjoinSimple.gen k 𝓑.t ^ (j : ℕ) : k⟮𝓑.t⟯) : K) * (𝓑.ω b * 𝓑.dual l) := by
        simp only [Med_100.s, IntermediateField.coe_pow, AdjoinSimple.coe_gen]
        ring
      rw [hy, trace_base_mul, 𝓑.trace_dual_basis_mul]
      by_cases h : l = b
      · subst h
        simp
      · simp [h, Ne.symm h]
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨q, hq, hq'⟩ := hy
    obtain ⟨r, hr, hr'⟩ := hz
    exact ⟨q + r, Submodule.add_mem _ hq hr, by simp [add_mul, hq', hr']⟩
  | smul c y _ hy =>
    obtain ⟨q, hq, hq'⟩ := hy
    refine ⟨c • q, Submodule.smul_mem _ c hq, ?_⟩
    rw [smul_mul_assoc, LinearMap.map_smul_of_tower, IntermediateField.coe_smul, hq', map_smul]

theorem mem_span_of_trace_degree [CharZero k] {x : K}
    (h : ∀ b, ∃ q ∈ degreeLT k (𝓑.d b - 1), (Algebra.trace k⟮𝓑.t⟯ K (x * 𝓑.ω b) : K) = aeval 𝓑.t q) :
    x ∈ Submodule.span k (Set.range 𝓑.s) := by
  rw [cone_opposite_map_estimate 𝓑 x]
  refine Submodule.sum_mem _ fun b _ => ?_
  obtain ⟨q, hq, hq'⟩ := h b
  rw [hq', aeval_eq_sum_range, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : j < 𝓑.d b - 1
  · rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨b, ⟨j, hj⟩⟩, rfl⟩)
  · rw [coeff_eq_zero_of_degree_lt, zero_smul, zero_mul]
    · exact Submodule.zero_mem _
    · exact lt_of_lt_of_le (mem_degreeLT.mp hq) (by exact_mod_cast not_lt.mp hj)

theorem exists_trace_polynomial_of_span [CharZero k] {s : K} (hs : s ∈ Submodule.span k (Set.range 𝓑.s))
    (polynomial_criterion_of_level_bounds : 𝓑.t * s ∈ Submodule.span k (Set.range 𝓑.s)) (a : Fin (𝓑.m + 1)) :
    ∃ q : k[X], (q = 0 ∨ q.natDegree + 3 ≤ 𝓑.d a) ∧
      (Algebra.trace k⟮𝓑.t⟯ K (s * 𝓑.ω a) : K) = aeval 𝓑.t q := by
  obtain ⟨q, -, hq⟩ := exists_trace_polynomial_degree_lt 𝓑 hs a
  obtain ⟨q', h_arg_592, hq'⟩ := exists_trace_polynomial_degree_lt 𝓑 polynomial_criterion_of_level_bounds a
  refine ⟨q, ?_, hq⟩
  have heq : q' = X * q := by
    apply (transcendental_iff_injective.mp 𝓑.transcendental)
    rw [← hq', show 𝓑.t * s * 𝓑.ω a = ((AdjoinSimple.gen k 𝓑.t : k⟮𝓑.t⟯) : K) * (s * 𝓑.ω a) by
      rw [AdjoinSimple.coe_gen, mul_assoc], trace_base_mul, IntermediateField.coe_mul, AdjoinSimple.coe_gen, hq,
      map_mul, aeval_X]
  by_cases h0 : q = 0
  · exact Or.inl h0
  · right
    rw [heq, mem_degreeLT] at h_arg_592
    have hX : X * q ≠ 0 := mul_ne_zero X_ne_zero h0
    have := (natDegree_lt_iff_degree_lt hX).mpr h_arg_592
    rw [natDegree_X_mul h0] at this
    omega

theorem basis_mul_mem_span_of_degree_le_one [CharZero k] {s : K} (hs : s ∈ Submodule.span k (Set.range 𝓑.s))
    (polynomial_criterion_of_level_bounds : 𝓑.t * s ∈ Submodule.span k (Set.range 𝓑.s)) {l : Fin (𝓑.m + 1)} (hl : 𝓑.d l ≤ 1) :
    𝓑.ω l * s ∈ Submodule.span k (Set.range 𝓑.s) := by
  choose q hq hq' using exists_trace_polynomial_of_span 𝓑 hs polynomial_criterion_of_level_bounds
  refine mem_span_of_trace_degree 𝓑 fun b => ⟨∑ a, 𝓑.table l b a * q a, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun a _ => ?_
    by_cases hT : 𝓑.table l b a = 0
    · rw [hT, zero_mul]
      exact Submodule.zero_mem _
    rcases hq a with h0 | exists_weighted_homogeneous_monic_relation
    · rw [h0, mul_zero]
      exact Submodule.zero_mem _
    have hle := 𝓑.transition_compatibility l b a hT
    rw [mem_degreeLT]
    refine degree_le_natDegree.trans_lt ?_
    have := natDegree_mul_le (p := 𝓑.table l b a) (q := q a)
    exact_mod_cast (show (𝓑.table l b a * q a).natDegree < 𝓑.d b - 1 by omega)
  · have hmul : 𝓑.ω l * s * 𝓑.ω b = s * (𝓑.ω l * 𝓑.ω b) := by ring
    rw [hmul, 𝓑.mul_eq, Finset.mul_sum, map_sum, IntermediateField.coe_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← AdjoinSimple.coe_aeval_gen_apply, mul_left_comm, trace_base_mul, IntermediateField.coe_mul,
      AdjoinSimple.coe_aeval_gen_apply, hq' a, map_mul]

theorem mem_of_trace_orthogonal {E : IntermediateField k K} (hF : k⟮𝓑.t⟯ ≤ E)
    (hω : ∀ l, 𝓑.d l ≤ 1 → 𝓑.ω l ∈ E) (h_loc_16134 : ∀ l, ¬ 𝓑.d l ≤ 1 → 𝓑.dual l ∈ E) {z : K}
    (hz : ∀ y ∈ E, Algebra.trace k⟮𝓑.t⟯ K (z * y) = 0) : z ∈ E := by
  rw [← 𝓑.ω.sum_repr z]
  refine sum_mem fun a _ => ?_
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
  by_cases ha : 𝓑.d a ≤ 1
  · exact mul_mem (hF (𝓑.ω.repr z a).2) (hω a ha)
  · rw [← trace_mul_dual, hz _ (h_loc_16134 a ha)]
    simp

theorem eq_top_of_trace_orthogonal [CharZero k] {E : IntermediateField k K} (hF : k⟮𝓑.t⟯ ≤ E)
    (h_loc_2977 : ∀ z : K, (∀ y ∈ E, Algebra.trace k⟮𝓑.t⟯ K (z * y) = 0) → z ∈ E) : E = ⊤ := by
  have := finite_dimensional_of_algebraic_subextension 𝓑
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let L := extendScalars hF
  refine eq_top_iff.mpr fun x _ => ?_
  have hr : (Module.finrank L K : L) ≠ 0 := by
    intro h
    have h' := congrArg (algebraMap L K) h
    rw [map_natCast, map_zero] at h'
    exact (Nat.cast_ne_zero.mpr Module.finrank_pos.ne') h'
  set p : L := (Module.finrank L K : L)⁻¹ * Algebra.trace L K x with hp
  have trace_bound_of_entry_bounds : Algebra.trace L K (x - algebraMap L K p) = 0 := by
    rw [map_sub, Algebra.trace_algebraMap, nsmul_eq_mul, hp, ← mul_assoc, mul_inv_cancel₀ hr, one_mul,
      sub_self]
  have hz : x - algebraMap L K p ∈ E := by
    refine h_loc_2977 _ fun y hy => ?_
    have hyL : (x - algebraMap L K p) * y = (⟨y, (mem_extendScalars hF).mpr hy⟩ : L) • (x - algebraMap L K p) := by
      rw [Algebra.smul_def, mul_comm]
      rfl
    rw [← Algebra.trace_trace (S := L), hyL, LinearMap.map_smul, trace_bound_of_entry_bounds, smul_zero, map_zero]
  have h_loc_19534 : algebraMap L K p ∈ E := (mem_extendScalars hF).mp p.2
  simpa using add_mem hz h_loc_19534

end w_arith.tower_pairing_criterion.curve_field_generation

namespace w_arith.tower_pairing_criterion
open IntermediateField
open Corollaries_1.Curves_1 (Med_100)

theorem curve_field_generation_holds : curve_field_generation := by
  intro eval2_smul_of_is_homogeneous pairing_sub_left k K _ _ _ _ h_loc_11649 t s ht hs0 h_arg_1295 h_arg_9611 σ hσ h_arg_864
  obtain ⟨𝓑, rfl, hsmooth⟩ := eval2_smul_of_is_homogeneous k K h_loc_11649 t ht
  obtain ⟨hind, hlo_136, -, h_loc_17065, -⟩ := pairing_sub_left k K 𝓑
  have : FiniteDimensional k (Submodule.span k (Set.range 𝓑.s)) :=
    FiniteDimensional.span_of_finite k (Set.finite_range _)
  have hle : Submodule.span k (Set.range σ) ≤ Submodule.span k (Set.range 𝓑.s) :=
    Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact hlo_136 _ (h_arg_864 a))
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [finrank_span_eq_card hσ, finrank_span_eq_card hind, Fintype.card_fin, h_loc_17065 hsmooth])
  set E := adjoin k (insert 𝓑.t (Set.range σ))
  have h_mem_1879 : ∀ x ∈ Submodule.span k (Set.range 𝓑.s), x ∈ E := by
    intro x hx
    rw [← heq] at hx
    refine (Submodule.span_le (p := Subalgebra.toSubmodule E.toSubalgebra)).mpr ?_ hx
    rintro _ ⟨a, rfl⟩
    exact subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨a, rfl⟩)
  have hF : k⟮𝓑.t⟯ ≤ E := adjoin_simple_le_iff.mpr (subset_adjoin _ _ (Set.mem_insert _ _))
  have h_le_329 : s ∈ Submodule.span k (Set.range 𝓑.s) := hlo_136 _ h_arg_1295
  have h_mem_1713 : 𝓑.t * s ∈ Submodule.span k (Set.range 𝓑.s) := hlo_136 _ h_arg_9611
  have hω : ∀ l, 𝓑.d l ≤ 1 → 𝓑.ω l ∈ E := fun l hl => by
    have h := div_mem (h_mem_1879 _ (curve_field_generation.basis_mul_mem_span_of_degree_le_one 𝓑 h_le_329 h_mem_1713 hl)) (h_mem_1879 _ h_le_329)
    rwa [mul_div_cancel_right₀ _ hs0] at h
  have h_loc_16134 : ∀ l, ¬ 𝓑.d l ≤ 1 → 𝓑.dual l ∈ E := fun l hl => by
    have h := h_mem_1879 _ (hlo_136 _ (hsmooth ⟨l, ⟨0, by omega⟩⟩))
    simpa [Med_100.s] using h
  exact curve_field_generation.eq_top_of_trace_orthogonal 𝓑 hF (fun z hz => curve_field_generation.mem_of_trace_orthogonal 𝓑 hF hω h_loc_16134 hz)

end w_arith.tower_pairing_criterion
