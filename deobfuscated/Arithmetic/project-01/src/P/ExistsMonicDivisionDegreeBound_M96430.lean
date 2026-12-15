import Mathlib
import P.ExistsIntegralCommutatorExpansion_M78230
import P.EqZeroOfInverseEval_M13901
import P.ModularAnalyticIndex_M87824

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.S

namespace IntegralElements_3

section Lie

variable {C : Type} [Field C] [CharZero C]

theorem rational_triple_induction (P : (Fin 3 → C) → Prop) (log_height_add_le_of_finrank_le : ∀ p q, P p → P q → P (p + q))
    (aeval_smul_of_homogeneous_2 : ∀ (t : C) p, P p → P (t • p)) (h0 : P ![1, 0, 0]) (h1 : P ![0, 1, 0])
    (h2 : P ![0, 0, 1]) : ∀ p, P p := by
  intro p
  have e : p = p 0 • ![1, 0, 0] + p 1 • ![0, 1, 0] + p 2 • ![0, 0, 1] := by
    ext j; fin_cases j <;> simp
  rw [e]
  exact log_height_add_le_of_finrank_le _ _ (log_height_add_le_of_finrank_le _ _ (aeval_smul_of_homogeneous_2 _ _ h0) (aeval_smul_of_homogeneous_2 _ _ h1)) (aeval_smul_of_homogeneous_2 _ _ h2)

theorem bracket_zero_right (p : Fin 3 → C) : exists_integral_commutator_expansion p 0 = 0 := by
  ext j; fin_cases j <;> simp [exists_integral_commutator_expansion]

theorem bracket_zero_left (p : Fin 3 → C) : exists_integral_commutator_expansion 0 p = 0 := by
  ext j; fin_cases j <;> simp [exists_integral_commutator_expansion]

theorem first_second_basis_product : exists_integral_commutator_expansion (![1, 0, 0] : Fin 3 → C) ![0, 1, 0] = ![1, 0, 0] := by
  ext j; fin_cases j <;> simp [exists_integral_commutator_expansion]

theorem first_third_basis_product : (1 / 2 : C) • exists_integral_commutator_expansion (![1, 0, 0] : Fin 3 → C) ![0, 0, 1] = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [exists_integral_commutator_expansion]

theorem neg_bracket_basis : (-1 : C) • exists_integral_commutator_expansion (![0, 0, 1] : Fin 3 → C) ![0, 1, 0] = ![0, 0, 1] := by
  ext j; fin_cases j <;> simp [exists_integral_commutator_expansion]

theorem third_first_basis_product : (-1 / 2 : C) • exists_integral_commutator_expansion (![0, 0, 1] : Fin 3 → C) ![1, 0, 0] = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [exists_integral_commutator_expansion]

theorem forall_of_nonzero_triple (P : (Fin 3 → C) → Prop) (log_height_add_le_of_finrank_le : ∀ p q, P p → P q → P (p + q))
    (aeval_smul_of_homogeneous_2 : ∀ (t : C) p, P p → P (t • p)) (h_loc_19016 : ∀ r p, P p → P (exists_integral_commutator_expansion r p)) (p : Fin 3 → C)
    (hp : P p) (eva_108 : p ≠ 0) : ∀ q, P q := by
  have he0 : P ![1, 0, 0] := by
    by_cases h2 : p 2 = 0
    · by_cases h1 : p 1 = 0
      · have h0 : p 0 ≠ 0 := by
          intro h0; apply eva_108; ext j; fin_cases j <;> simp [h0, h1, h2]
        have e : ((p 0)⁻¹ : C) • p = ![1, 0, 0] := by
          ext j; fin_cases j <;> simp [h0, h1, h2]
        rw [← e]; exact aeval_smul_of_homogeneous_2 _ _ hp
      · have e : ((p 1)⁻¹ : C) • exists_integral_commutator_expansion ![1, 0, 0] p = ![1, 0, 0] := by
          ext j; fin_cases j <;> simp [exists_integral_commutator_expansion, h1, h2]
        rw [← e]; exact aeval_smul_of_homogeneous_2 _ _ (h_loc_19016 _ _ hp)
    · have e : ((2 * p 2)⁻¹ : C) • exists_integral_commutator_expansion ![1, 0, 0] (exists_integral_commutator_expansion ![1, 0, 0] p) = ![1, 0, 0] := by
        ext j; fin_cases j <;> simp [exists_integral_commutator_expansion] <;> field_simp
      rw [← e]; exact aeval_smul_of_homogeneous_2 _ _ (h_loc_19016 _ _ (h_loc_19016 _ _ hp))
  have he1 : P ![0, 1, 0] := by
    rw [← third_first_basis_product]; exact aeval_smul_of_homogeneous_2 _ _ (h_loc_19016 _ _ he0)
  have intertwine_transformed_operator : P ![0, 0, 1] := by
    rw [← neg_bracket_basis]; exact aeval_smul_of_homogeneous_2 _ _ (h_loc_19016 _ _ he1)
  exact rational_triple_induction P log_height_add_le_of_finrank_le aeval_smul_of_homogeneous_2 he0 he1 intertwine_transformed_operator

variable {ι : Type}

theorem exists_linear_equiv_of_kernel_le (h : Submodule C (ι → Fin 3 → C)) (h_loc_19016 : ∀ u ∈ h, ∀ v ∈ h, combine_triples u v ∈ h)
    (hsurj : ∀ (i : ι) (q : Fin 3 → C), ∃ u ∈ h, u i = q) (i k : ι)
    (exists_det_difference_representation : ∀ u ∈ h, u i = 0 → u k = 0) :
    ∃ θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C),
      (∀ p q, θ (exists_integral_commutator_expansion p q) = exists_integral_commutator_expansion (θ p) (θ q)) ∧ ∀ u ∈ h, u k = θ (u i) := by
  choose F hFg hFi using fun p => hsurj i p
  have key : ∀ u ∈ h, F (u i) k = u k := by
    intro u hu
    have hd := h.sub_mem (hFg (u i)) hu
    have := exists_det_difference_representation _ hd (by rw [Pi.sub_apply, hFi, sub_self])
    rwa [Pi.sub_apply, sub_eq_zero] at this
  let L : (Fin 3 → C) →ₗ[C] (Fin 3 → C) :=
    { toFun := fun p => F p k
      map_add' := fun p q => by
        have := key _ (h.add_mem (hFg p) (hFg q))
        simp only [Pi.add_apply, hFi] at this
        exact this
      map_smul' := fun t p => by
        have := key _ (h.smul_mem t (hFg p))
        simp only [Pi.smul_apply, hFi] at this
        exact this }
  have hL : ∀ p, L p = F p k := fun _ => rfl
  have h_surj_31 : Function.Surjective L := by
    intro q
    obtain ⟨u, hu, h_le_4326⟩ := hsurj k q
    exact ⟨u i, by rw [hL, key u hu, h_le_4326]⟩
  have h_inj_47 : Function.Injective L := LinearMap.injective_iff_surjective.mpr h_surj_31
  have hbij : Function.Bijective L := ⟨h_inj_47, h_surj_31⟩
  refine ⟨LinearEquiv.ofBijective L hbij, fun p q => ?_, fun u hu => ?_⟩
  · simp only [LinearEquiv.ofBijective_apply, hL]
    have := key _ (h_loc_19016 _ (hFg p) _ (hFg q))
    simp only [combine_triples, hFi] at this
    exact this
  · simp only [LinearEquiv.ofBijective_apply, hL]
    exact (key u hu).symm

theorem eq_top_of_surjective_and_separating [Fintype ι] (h : Submodule C (ι → Fin 3 → C))
    (h_loc_19016 : ∀ u ∈ h, ∀ v ∈ h, combine_triples u v ∈ h)
    (hsurj : ∀ (i : ι) (q : Fin 3 → C), ∃ u ∈ h, u i = q)
    (hN : ∀ i k : ι, i ≠ k → ∃ u ∈ h, u i = 0 ∧ u k ≠ 0) : h = ⊤ := by
  classical
  have reduce_to_relatively_closed_field : ∀ a b : ι, a ≠ b → ∀ p, ∃ u ∈ h, u a = 0 ∧ u b = p := by
    intro a b hab
    obtain ⟨u0, hu0, h_arg_1325, h_arg_10777⟩ := hN a b hab
    refine forall_of_nonzero_triple (fun q => ∃ u ∈ h, u a = 0 ∧ u b = q) ?_ ?_ ?_ (u0 b)
      ⟨u0, hu0, h_arg_1325, rfl⟩ h_arg_10777
    · rintro p q ⟨u, hu, ha, hb⟩ ⟨u', hu', ha', hb'⟩
      exact ⟨u + u', h.add_mem hu hu', by simp [ha, ha'], by simp [hb, hb']⟩
    · rintro t p ⟨u, hu, ha, hb⟩
      exact ⟨t • u, h.smul_mem t hu, by simp [ha], by simp [hb]⟩
    · rintro r p ⟨u, hu, ha, hb⟩
      obtain ⟨w, hw, hwb⟩ := hsurj b r
      refine ⟨combine_triples w u, h_loc_19016 _ hw _ hu, ?_, ?_⟩
      · simp only [combine_triples, ha, bracket_zero_right]
      · simp only [combine_triples, hb, hwb]
  have weighted_and_affine_bounds : ∀ (A : Finset ι) (b : ι), b ∉ A → ∀ p, ∃ u ∈ h, u b = p ∧ ∀ a ∈ A, u a = 0 := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro b _ p
      obtain ⟨u, hu, hb⟩ := hsurj b p
      exact ⟨u, hu, hb, by simp⟩
    | @insert a A h_le_6884 ih =>
      intro b hb
      have hba : b ≠ a := fun e => hb (e ▸ Finset.mem_insert_self _ _)
      have h_loc_5200 : b ∉ A := fun e => hb (Finset.mem_insert_of_mem e)
      have key : ∀ r q, ∃ u ∈ h, u b = exists_integral_commutator_expansion r q ∧ ∀ x ∈ insert a A, u x = 0 := by
        intro r q
        obtain ⟨w, hw, hwb, h_lt_62⟩ := ih b h_loc_5200 r
        obtain ⟨z, hz, hza, hzb⟩ := reduce_to_relatively_closed_field a b (Ne.symm hba) q
        refine ⟨combine_triples w z, h_loc_19016 _ hw _ hz, by simp only [combine_triples, hwb, hzb], ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with hx | hx
        · subst hx; simp only [combine_triples, hza, bracket_zero_right]
        · simp only [combine_triples, h_lt_62 x hx, bracket_zero_left]
      refine rational_triple_induction (fun q => ∃ u ∈ h, u b = q ∧ ∀ x ∈ insert a A, u x = 0)
        ?_ ?_ ?_ ?_ ?_
      · rintro p q ⟨u, hu, hb1, hb2⟩ ⟨u', hu', h_loc_12395, hb2'⟩
        exact ⟨u + u', h.add_mem hu hu', by simp [hb1, h_loc_12395],
          fun x hx => by simp [hb2 x hx, hb2' x hx]⟩
      · rintro t p ⟨u, hu, hb1, hb2⟩
        exact ⟨t • u, h.smul_mem t hu, by simp [hb1], fun x hx => by simp [hb2 x hx]⟩
      · obtain ⟨u, hu, hb1, hb2⟩ := key ![1, 0, 0] ![0, 1, 0]
        exact ⟨u, hu, hb1.trans first_second_basis_product, hb2⟩
      · obtain ⟨u, hu, hb1, hb2⟩ := key ![1, 0, 0] ![0, 0, 1]
        exact ⟨(1 / 2 : C) • u, h.smul_mem _ hu, by rw [Pi.smul_apply, hb1, first_third_basis_product],
          fun x hx => by rw [Pi.smul_apply, hb2 x hx, smul_zero]⟩
      · obtain ⟨u, hu, hb1, hb2⟩ := key ![0, 0, 1] ![0, 1, 0]
        exact ⟨(-1 : C) • u, h.smul_mem _ hu, by rw [Pi.smul_apply, hb1, neg_bracket_basis],
          fun x hx => by rw [Pi.smul_apply, hb2 x hx, smul_zero]⟩
  rw [eq_top_iff]
  intro v _
  rw [← Finset.univ_sum_single v]
  refine h.sum_mem fun b _ => ?_
  obtain ⟨u, hu, hb, hz⟩ := weighted_and_affine_bounds (Finset.univ.erase b) b (by simp) (v b)
  have e : u = Pi.single b (v b) := by
    funext x
    by_cases hx : x = b
    · subst hx; simp [hb]
    · rw [hz x (by simp [hx]), Pi.single_eq_of_ne hx]
  rw [← e]; exact hu

end Lie

end IntegralElements_3

theorem dominates_ackermann_1 : AnalyticFieldExtensions_1.S.DominatesAckermann := by
  intro C _ _ ι _ h h_loc_19016 eva_108 hsurj
  classical
  by_contra hcon
  apply eva_108
  refine IntegralElements_3.eq_top_of_surjective_and_separating h h_loc_19016 hsurj fun i k hik => ?_
  by_contra hno
  push_neg at hno
  exact hcon ⟨i, k, hik, IntegralElements_3.exists_linear_equiv_of_kernel_le h h_loc_19016 hsurj i k hno⟩

end AnalyticFieldExtensions_1.S

namespace AnalyticFieldExtensions_1.S

namespace IntegralElements_3

section Omega

variable {C K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

theorem initial_term_apply (u : ι → Fin 3 → C) (i : ι) (j : Fin 3) :
    exists_map_of_aeval_eq_zero_iff C K ι u i j = algebraMap C K (u i j) := rfl

theorem omega_of_field_condition (h3f : subfield_polynomial_condition_3) (t l s r : K) : omega (C := C) t l s r 0 = 0 := by
  have e := h3f C K t l s r 1 0 0
  simpa using e

def derivation_to_triples (h3f : subfield_polynomial_condition_3) (t l s r : ι → K) : Derivation C K K →ₗ[K] (ι → Fin 3 → K) where
  toFun δ := derivation_triples t l s r δ
  map_add' δ δ' := by
    funext i
    have e := h3f C K (t i) (l i) (s i) (r i) 1 δ δ'
    simpa [derivation_triples] using e
  map_smul' f δ := by
    funext i
    have e := h3f C K (t i) (l i) (s i) (r i) f δ 0
    simpa [derivation_triples, omega_of_field_condition h3f] using e

theorem derivation_to_triples_eq (h3f : subfield_polynomial_condition_3) (t l s r : ι → K) (δ : Derivation C K K) :
    derivation_to_triples h3f t l s r δ = derivation_triples t l s r δ := rfl

theorem triples_eq_range_derivation (h3f : subfield_polynomial_condition_3) (t l s r : ι → K) :
    triple_coordinate_subspace C t l s r = LinearMap.range (derivation_to_triples (C := C) h3f t l s r) := by
  unfold triple_coordinate_subspace
  rw [show Set.range (derivation_triples (C := C) t l s r) = Set.range (derivation_to_triples (C := C) h3f t l s r) from rfl,
    ← LinearMap.coe_range, Submodule.span_eq]

theorem mem_derivation_range_iff (h3f : subfield_polynomial_condition_3) (t l s r : ι → K) (v : ι → Fin 3 → K) :
    v ∈ triple_coordinate_subspace C t l s r ↔ ∃ δ : Derivation C K K, derivation_triples t l s r δ = v := by
  rw [triples_eq_range_derivation h3f]; rfl

theorem map_commutator_expansion (u v : Fin 3 → C) :
    exists_integral_commutator_expansion (fun j => algebraMap C K (u j)) (fun j => algebraMap C K (v j)) =
      fun j => algebraMap C K (exists_integral_commutator_expansion u v j) := by
  funext j; fin_cases j <;> simp [exists_integral_commutator_expansion, map_ofNat]

theorem span_range_initial_term [Fintype ι] : Submodule.span K (Set.range (exists_map_of_aeval_eq_zero_iff C K ι)) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro v _
  have e : v = ∑ i, ∑ j : Fin 3, v i j • exists_map_of_aeval_eq_zero_iff C K ι (fun a b => if a = i ∧ b = j then (1 : C) else 0) := by
    funext a b
    simp [initial_term_apply, Finset.sum_apply, ite_and, apply_ite (algebraMap C K), Finset.sum_ite_eq]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem derivation_vanishes_of_decomposition (h3a : intermediate_field_polynomial_condition_14) {t l s r : ι → K} {LieDirectSumDecomposition : Set (Derivation C K K)}
    (hs : Std C K ι t l s r LieDirectSumDecomposition) (D : Derivation C K K) (hD : D ∈ LieDirectSumDecomposition) :
    derivation_triples t l s r D = 0 := by
  funext i
  obtain ⟨e1, e2, spe_100⟩ := hs.exists_polynomial_relations_of_integral D hD i
  exact h3a C K (t i) (l i) (s i) (r i) D (hs.section_ne_zero_of_interpolation i) e1 e2 spe_100

end Omega

end IntegralElements_3

open IntegralElements_3 in
theorem finite_field_family_of_algebra (h_arg_2478 : intermediate_polynomial_condition_6) (h3a : intermediate_field_polynomial_condition_14) (h3f : subfield_polynomial_condition_3) : intermediate_field_polynomial_condition_79 := by
  intro C K _ _ _ _ _ _ ι _ t l s r LieDirectSumDecomposition hs hr hU
  obtain ⟨hfin, hle⟩ := h_arg_2478 C K hs.fg
  obtain ⟨D, hD, hD0⟩ := hs.ne
  set ω := derivation_to_triples (C := C) h3f t l s r
  have hsurj : LinearMap.range ω = ⊤ := by rw [← triples_eq_range_derivation h3f]; exact hU
  have exists_det_difference_representation : LinearMap.ker ω ≠ ⊥ := by
    intro hb
    apply hD0
    have : D ∈ LinearMap.ker ω := derivation_vanishes_of_decomposition h3a hs D hD
    rw [hb] at this
    exact this
  have hrn := LinearMap.finrank_range_add_finrank_ker ω
  rw [hsurj, finrank_top] at hrn
  have hpos : 0 < Module.finrank K (LinearMap.ker ω) := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    exact exists_det_difference_representation (Submodule.finrank_eq_zero.mp h0)
  have hdim : Module.finrank K (ι → Fin 3 → K) = Fintype.card ι * 3 := by
    simp [Module.finrank_pi_fintype]
  have h1 : ((Module.finrank K (Derivation C K K) : ℕ) : ℕ∞) ≤ 3 * (Fintype.card ι : ℕ∞) :=
    hle.trans hr
  have h2 : Module.finrank K (Derivation C K K) ≤ 3 * Fintype.card ι := by exact_mod_cast h1
  omega

open IntegralElements_3 in
theorem finite_field_family_extension (h_loc_20182 : intermediate_field_polynomial_condition_79) : field_polynomial_lift_condition := by
  intro C K _ _ _ _ _ _ ι _ t l s r LieDirectSumDecomposition hs hr htop
  apply h_loc_20182 C K ι t l s r LieDirectSumDecomposition hs hr
  rw [eq_top_iff, ← span_range_initial_term (C := C) (K := K) (ι := ι)]
  rw [Submodule.span_le]
  rintro _ ⟨u, rfl⟩
  have : u ∈ linear_relation_space C t l s r := by rw [htop]; trivial
  exact this

open IntegralElements_3 in
theorem finite_field_bound_of_algebra (h_le_2024 : intermediate_polynomial_condition_8) (h3f : subfield_polynomial_condition_3) : intermediate_field_relation_condition_7 := by
  intro C K _ _ _ _ _ _ ι _ t l s r LieDirectSumDecomposition hs u hu v wed_100
  have hu' : exists_map_of_aeval_eq_zero_iff C K ι u ∈ triple_coordinate_subspace C t l s r := hu
  have hv' : exists_map_of_aeval_eq_zero_iff C K ι v ∈ triple_coordinate_subspace C t l s r := wed_100
  rw [mem_derivation_range_iff h3f] at hu' hv'
  obtain ⟨δ, hδ⟩ := hu'
  obtain ⟨δ', prime_measure_eq_3⟩ := hv'
  show exists_map_of_aeval_eq_zero_iff C K ι (combine_triples u v) ∈ triple_coordinate_subspace C t l s r
  rw [mem_derivation_range_iff h3f]
  refine ⟨⁅δ, δ'⁆, ?_⟩
  funext i
  have e := h_le_2024 C K (t i) (l i) (s i) (r i) δ δ' (hs.section_ne_zero_of_interpolation i) (hs.coeff_ne_zero_1 i) (hs.coeff_ne_one i)
  have e1 : omega (t i) (l i) (s i) (r i) δ = fun j => algebraMap C K (u i j) :=
    congrFun hδ i
  have e2 : omega (t i) (l i) (s i) (r i) δ' = fun j => algebraMap C K (v i j) :=
    congrFun prime_measure_eq_3 i
  show omega (t i) (l i) (s i) (r i) ⁅δ, δ'⁆ = fun j => algebraMap C K (exists_integral_commutator_expansion (u i) (v i) j)
  rw [e, e1, e2, map_commutator_expansion]
  funext j
  simp

end AnalyticFieldExtensions_1.S

namespace AnalyticFieldExtensions_1.S

namespace IntegralElements_3

section Stable

variable {C K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

def exists_monic_division_degree_bound (D : Derivation C K K) (v : ι → Fin 3 → K) : ι → Fin 3 → K := fun i j => D (v i j)

theorem derivation_preserves_relation (h3a : intermediate_field_polynomial_condition_14) (h_le_2024 : intermediate_polynomial_condition_8) (h3f : subfield_polynomial_condition_3) {t l s r : ι → K}
    {LieDirectSumDecomposition : Set (Derivation C K K)} (hs : Std C K ι t l s r LieDirectSumDecomposition) (D : Derivation C K K) (hD : D ∈ LieDirectSumDecomposition)
    (v : ι → Fin 3 → K) (wed_100 : v ∈ triple_coordinate_subspace C t l s r) : exists_monic_division_degree_bound D v ∈ triple_coordinate_subspace C t l s r := by
  rw [mem_derivation_range_iff h3f] at wed_100 ⊢
  obtain ⟨δ', rfl⟩ := wed_100
  refine ⟨⁅D, δ'⁆, ?_⟩
  have h0 := derivation_vanishes_of_decomposition h3a hs D hD
  funext i
  have e := h_le_2024 C K (t i) (l i) (s i) (r i) D δ' (hs.section_ne_zero_of_interpolation i) (hs.coeff_ne_zero_1 i) (hs.coeff_ne_one i)
  have e0 : omega (t i) (l i) (s i) (r i) D = 0 := congrFun h0 i
  show omega (t i) (l i) (s i) (r i) ⁅D, δ'⁆ = fun j => D (omega (t i) (l i) (s i) (r i) δ' j)
  rw [e, e0, bracket_zero_left]
  funext j
  simp

theorem relation_le_span_initial_terms (h3a : intermediate_field_polynomial_condition_14) (h_le_2024 : intermediate_polynomial_condition_8) (h3f : subfield_polynomial_condition_3) [Fintype ι] {t l s r : ι → K}
    {LieDirectSumDecomposition : Set (Derivation C K K)} (hs : Std C K ι t l s r LieDirectSumDecomposition) :
    triple_coordinate_subspace C t l s r ≤ Submodule.span K (exists_map_of_aeval_eq_zero_iff C K ι '' (linear_relation_space C t l s r : Set (ι → Fin 3 → C))) := by
  classical
  set V := triple_coordinate_subspace C t l s r
  set W := Submodule.span K (exists_map_of_aeval_eq_zero_iff C K ι '' (linear_relation_space C t l s r : Set (ι → Fin 3 → C)))
  let supp : (ι → Fin 3 → K) → Finset (ι × Fin 3) :=
    fun v => Finset.univ.filter fun p => v p.1 p.2 ≠ 0
  have h_iff_49 : ∀ v p, p ∈ supp v ↔ v p.1 p.2 ≠ 0 := fun v p => by simp [supp]
  have h_loc_16464 : ∀ v : ι → Fin 3 → K, v ≠ 0 → ∃ p, p ∈ supp v := by
    intro v height_cons_one_le_sum
    by_contra hno
    push_neg at hno
    apply height_cons_one_le_sum
    funext i j
    by_contra eva_108
    exact hno (i, j) ((h_iff_49 v (i, j)).mpr eva_108)
  suffices H : ∀ n : ℕ, ∀ v ∈ V, (supp v).card ≤ n → v ∈ W from fun v wed_100 => H _ v wed_100 le_rfl
  intro n
  induction n with
  | zero =>
    intro v _ hc
    have : v = 0 := by
      by_contra height_cons_one_le_sum
      obtain ⟨p, hp⟩ := h_loc_16464 v height_cons_one_le_sum
      have := Finset.card_pos.mpr ⟨_, hp⟩
      omega
    rw [this]; exact W.zero_mem
  | succ n ih =>
    intro v wed_100 hc
    by_cases hA : ∃ w ∈ V, w ≠ 0 ∧ supp w ⊆ supp v ∧ (supp w).card < (supp v).card
    · obtain ⟨w, hwV, hw0, hws, hwc⟩ := hA
      have h_loc_7434 : w ∈ W := ih w hwV (by omega)
      obtain ⟨p, hp⟩ := h_loc_16464 w hw0
      have hwp : w p.1 p.2 ≠ 0 := (h_iff_49 w p).mp hp
      set c := v p.1 p.2 / w p.1 p.2 with h_arg_3144
      have hv' : v - c • w ∈ V := V.sub_mem wed_100 (V.smul_mem c hwV)
      have hsub : supp (v - c • w) ⊆ (supp v).erase p := by
        intro q hq
        rw [h_iff_49] at hq
        rw [Finset.mem_erase]
        refine ⟨?_, ?_⟩
        · intro hqp
          apply hq
          rw [hqp]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h_arg_3144, div_mul_cancel₀ _ hwp,
            sub_self]
        · rw [h_iff_49]
          intro h_le_85
          apply hq
          have hwq : w q.1 q.2 = 0 := by
            by_contra eva_108
            exact (h_iff_49 v q).mp (hws ((h_iff_49 w q).mpr eva_108)) h_le_85
          simp [h_le_85, hwq]
      have hcard : (supp (v - c • w)).card ≤ n := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (hws hp)] at h1
        omega
      have := W.add_mem (ih _ hv' hcard) (W.smul_mem c h_loc_7434)
      simpa using this
    · by_cases height_cons_one_le_sum : v = 0
      · rw [height_cons_one_le_sum]; exact W.zero_mem
      obtain ⟨p, hp⟩ := h_loc_16464 v height_cons_one_le_sum
      have hvp : v p.1 p.2 ≠ 0 := (h_iff_49 v p).mp hp
      set u := (v p.1 p.2)⁻¹ • v with h_arg_6372
      have huV : u ∈ V := V.smul_mem _ wed_100
      have height_linear_forms_le : u p.1 p.2 = 1 := by simp [h_arg_6372, hvp]
      have hconst : ∀ D ∈ LieDirectSumDecomposition, exists_monic_division_degree_bound D u = 0 := by
        intro D hD
        by_contra eva_108
        have h_subset_46 : supp (exists_monic_division_degree_bound D u) ⊆ supp v := by
          intro q hq
          rw [h_iff_49] at hq
          rw [h_iff_49]
          intro h_le_85
          apply hq
          simp [exists_monic_division_degree_bound, h_arg_6372, h_le_85]
        apply hA
        refine ⟨exists_monic_division_degree_bound D u, derivation_preserves_relation h3a h_le_2024 h3f hs D hD u huV, eva_108, h_subset_46, ?_⟩
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset h_subset_46]
        refine ⟨p, hp, ?_⟩
        rw [h_iff_49]
        simp [exists_monic_division_degree_bound, height_linear_forms_le]
      have exists_det_difference_representation : ∀ (i : ι) (j : Fin 3), ∃ c : C, algebraMap C K c = u i j := by
        intro i j
        refine hs.ker (u i j) fun D hD => ?_
        have := congrFun (congrFun (hconst D hD) i) j
        simpa [exists_monic_division_degree_bound] using this
      choose c hc using exists_det_difference_representation
      have hcu : exists_map_of_aeval_eq_zero_iff C K ι c = u := by funext i j; exact hc i j
      have h_mem_1800 : c ∈ linear_relation_space C t l s r := by
        show exists_map_of_aeval_eq_zero_iff C K ι c ∈ V
        rw [hcu]; exact huV
      have hvu : v = v p.1 p.2 • exists_map_of_aeval_eq_zero_iff C K ι c := by
        rw [hcu, h_arg_6372, smul_smul, mul_inv_cancel₀ hvp, one_smul]
      rw [hvu]
      exact W.smul_mem _ (Submodule.subset_span ⟨c, h_mem_1800, rfl⟩)

end Stable

end IntegralElements_3

open IntegralElements_3 in
theorem submodule_bound_of_algebra (h3a : intermediate_field_polynomial_condition_14) (h_le_2024 : intermediate_polynomial_condition_8) (h3f : subfield_polynomial_condition_3) : field_polynomial_descent_condition := by
  intro C K _ _ _ _ _ _ ι _ t l s r LieDirectSumDecomposition hs
  apply le_antisymm
  · exact relation_le_span_initial_terms h3a h_le_2024 h3f hs
  · rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    exact hu

end AnalyticFieldExtensions_1.S

namespace AnalyticFieldExtensions_1.S

namespace IntegralElements_3

section h_arg_11325

open Matrix

variable {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

theorem commutator_add_left (p p' q : Fin 3 → K) : exists_integral_commutator_expansion (p + p') q = exists_integral_commutator_expansion p q + exists_integral_commutator_expansion p' q := by
  funext j; fin_cases j <;> simp [exists_integral_commutator_expansion] <;> ring

theorem commutator_smul_left (c : K) (p q : Fin 3 → K) : exists_integral_commutator_expansion (c • p) q = c • exists_integral_commutator_expansion p q := by
  funext j; fin_cases j <;> simp [exists_integral_commutator_expansion] <;> ring

theorem bracket_add_right_1 (p q q' : Fin 3 → K) : exists_integral_commutator_expansion p (q + q') = exists_integral_commutator_expansion p q + exists_integral_commutator_expansion p q' := by
  funext j; fin_cases j <;> simp [exists_integral_commutator_expansion] <;> ring

theorem bracket_smul_right_field (c : K) (p q : Fin 3 → K) : exists_integral_commutator_expansion p (c • q) = c • exists_integral_commutator_expansion p q := by
  funext j; fin_cases j <;> simp [exists_integral_commutator_expansion] <;> ring

def bilinear_vector_product : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  LinearMap.mk₂ K exists_integral_commutator_expansion commutator_add_left commutator_smul_left bracket_add_right_1 bracket_smul_right_field

theorem triple_pairing_eq_commutator (p q : Fin 3 → K) : bilinear_vector_product p q = exists_integral_commutator_expansion p q := rfl

noncomputable def matrix_of_linear_equiv (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) : Matrix (Fin 3) (Fin 3) K :=
  (LinearMap.toMatrix' θ.toLinearMap).map (algebraMap C K)

theorem linear_equiv_matrix_mul_vec (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (q : Fin 3 → C) :
    matrix_of_linear_equiv (K := K) θ *ᵥ (fun j => algebraMap C K (q j)) = fun j => algebraMap C K (θ q j) := by
  funext j
  show ((LinearMap.toMatrix' θ.toLinearMap).map (algebraMap C K) *ᵥ (algebraMap C K ∘ q)) j = _
  rw [← RingHom.map_mulVec, LinearMap.toMatrix'_mulVec]
  rfl

theorem single_one_eq_algebra_map (a : Fin 3) :
    (Pi.single a (1 : K) : Fin 3 → K) = fun j => algebraMap C K ((Pi.single a (1 : C) : Fin 3 → C) j) := by
  funext j
  by_cases h : j = a
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem matrix_mul_vec_bracket (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (hθ : ∀ p q, θ (exists_integral_commutator_expansion p q) = exists_integral_commutator_expansion (θ p) (θ q))
    (p q : Fin 3 → K) : exists_integral_commutator_expansion (matrix_of_linear_equiv θ *ᵥ p) (matrix_of_linear_equiv θ *ᵥ q) = matrix_of_linear_equiv θ *ᵥ exists_integral_commutator_expansion p q := by
  have key : (bilinear_vector_product (K := K)).compl₁₂ (matrix_of_linear_equiv (K := K) θ).mulVecLin (matrix_of_linear_equiv (K := K) θ).mulVecLin =
      (bilinear_vector_product (K := K)).compr₂ (matrix_of_linear_equiv (K := K) θ).mulVecLin := by
    refine LinearMap.ext_basis (Pi.basisFun K (Fin 3)) (Pi.basisFun K (Fin 3)) fun a b => ?_
    simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, Matrix.mulVecLin_apply,
      Pi.basisFun_apply, triple_pairing_eq_commutator]
    rw [single_one_eq_algebra_map (C := C) a, single_one_eq_algebra_map (C := C) b, linear_equiv_matrix_mul_vec, linear_equiv_matrix_mul_vec, map_commutator_expansion,
      map_commutator_expansion, linear_equiv_matrix_mul_vec, hθ]
  have := LinearMap.congr_fun₂ key p q
  simpa only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, Matrix.mulVecLin_apply,
    triple_pairing_eq_commutator] using this

theorem matrix_mul_vec_eq_bilinear_product (p x : Fin 3 → K) : coordinate_matrix_2 p *ᵥ x = exists_integral_commutator_expansion p x := by
  funext j
  fin_cases j <;> simp [coordinate_matrix_2, exists_integral_commutator_expansion, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem matrix_transform_intertwines (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (hθ : ∀ p q, θ (exists_integral_commutator_expansion p q) = exists_integral_commutator_expansion (θ p) (θ q))
    (q : Fin 3 → K) : coordinate_matrix_2 (matrix_of_linear_equiv θ *ᵥ q) * matrix_of_linear_equiv θ = matrix_of_linear_equiv θ * coordinate_matrix_2 q := by
  rw [Matrix.ext_iff_mulVec]
  intro x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, matrix_mul_vec_eq_bilinear_product, matrix_mul_vec_eq_bilinear_product, matrix_mul_vec_bracket θ hθ]

theorem derivation_matrix_mul_1 (δ : Derivation C K K) (X Y : Matrix (Fin 3) (Fin 3) K) :
    (X * Y).map δ = X.map δ * Y + X * Y.map δ := by
  ext a b
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

theorem derivation_matrix_of_equiv (δ : Derivation C K K) (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) :
    (matrix_of_linear_equiv (K := K) θ).map δ = 0 := by
  ext a b
  simp [matrix_of_linear_equiv]

theorem derivation_matrix_one_1 (δ : Derivation C K K) : (1 : Matrix (Fin 3) (Fin 3) K).map δ = 0 := by
  ext a b
  by_cases h : a = b <;> simp [h]

noncomputable def ternary_coordinate_matrix {ι : Type} (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (t s r : ι → K) (i k : ι) :
    Matrix (Fin 3) (Fin 3) K :=
  ternary_parameter_matrix (t k) (s k) (r k) * matrix_of_linear_equiv θ * (ternary_parameter_matrix (t i) (s i) (r i))⁻¹

theorem relation_eq_span_initial_terms (h_le_2638 : ternary_matrix_det_eq_half) (h_loc_12920 : field_polynomial_condition) {ι : Type} [Fintype ι] {t l s r : ι → K}
    {LieDirectSumDecomposition : Set (Derivation C K K)} (hs : Std C K ι t l s r LieDirectSumDecomposition)
    (hU : triple_coordinate_subspace C t l s r = Submodule.span K (exists_map_of_aeval_eq_zero_iff C K ι '' (linear_relation_space C t l s r : Set (ι → Fin 3 → C))))
    (i k : ι) (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (hθ : ∀ p q, θ (exists_integral_commutator_expansion p q) = exists_integral_commutator_expansion (θ p) (θ q))
    (h_le_7363 : ∀ u ∈ linear_relation_space C t l s r, u k = θ (u i)) (δ : Derivation C K K) :
    (ternary_coordinate_matrix θ t s r i k).map δ =
      δ (l k) • (residue_matrix_condition_6.M.parameter_matrix_3 (l k) * ternary_coordinate_matrix θ t s r i k) - δ (l i) • (ternary_coordinate_matrix θ t s r i k * residue_matrix_condition_6.M.parameter_matrix_3 (l i)) := by
  have coefficient_norm_4 : ∀ v ∈ triple_coordinate_subspace C t l s r, v k = matrix_of_linear_equiv θ *ᵥ v i := by
    intro v wed_100
    rw [hU] at wed_100
    induction wed_100 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      show (fun j => algebraMap C K (u k j)) = matrix_of_linear_equiv θ *ᵥ (fun j => algebraMap C K (u i j))
      rw [h_le_7363 u hu, linear_equiv_matrix_mul_vec]
    | zero => simp
    | add x y _ _ hx hy => rw [Pi.add_apply, Pi.add_apply, hx, hy, Matrix.mulVec_add]
    | smul a x _ hx => rw [Pi.smul_apply, Pi.smul_apply, hx, Matrix.mulVec_smul]
  have h_loc_21469 : omega (t k) (l k) (s k) (r k) δ = matrix_of_linear_equiv θ *ᵥ omega (t i) (l i) (s i) (r i) δ :=
    coefficient_norm_4 _ (Submodule.subset_span ⟨δ, rfl⟩)
  have dif_105 : IsUnit (ternary_parameter_matrix (t i) (s i) (r i)).det := by
    rw [h_le_2638 K (t i) (s i) (r i) (hs.section_ne_zero_of_interpolation i)]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hMN := Matrix.mul_nonsing_inv _ dif_105
  have hNM := Matrix.nonsing_inv_mul _ dif_105
  set Mi := ternary_parameter_matrix (t i) (s i) (r i) with h_loc_12217
  set CompatibleLevelCorrespondences := ternary_parameter_matrix (t k) (s k) (r k) with hMk
  set rational_matrix_algebra_condition_1 := Mi⁻¹ with h_loc_11437
  set EvenAutomorphicFunctionConditions := matrix_of_linear_equiv (K := K) θ with h_loc_2794
  have h_loc_1758 : rational_matrix_algebra_condition_1.map δ = -(rational_matrix_algebra_condition_1 * (Mi.map δ * rational_matrix_algebra_condition_1)) := by
    have e := derivation_matrix_mul_1 δ Mi rational_matrix_algebra_condition_1
    rw [hMN, derivation_matrix_one_1] at e
    have e2 : rational_matrix_algebra_condition_1 * (Mi.map δ * rational_matrix_algebra_condition_1 + Mi * rational_matrix_algebra_condition_1.map δ) = 0 := by rw [← e, Matrix.mul_zero]
    rw [Matrix.mul_add, ← Matrix.mul_assoc rational_matrix_algebra_condition_1 Mi, hNM, Matrix.one_mul] at e2
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact e2
  have hi := h_loc_12920 C K (t i) (l i) (s i) (r i) δ (hs.section_ne_zero_of_interpolation i) (hs.coeff_ne_zero_1 i) (hs.coeff_ne_one i)
  have hk := h_loc_12920 C K (t k) (l k) (s k) (r k) δ (hs.section_ne_zero_of_interpolation k) (hs.coeff_ne_zero_1 k) (hs.coeff_ne_one k)
  rw [h_loc_21469] at hk
  rw [← h_loc_12217] at hi
  rw [← hMk] at hk
  have hcomm := matrix_transform_intertwines θ hθ (omega (t i) (l i) (s i) (r i) δ)
  have hcomm' : ∀ X : Matrix (Fin 3) (Fin 3) K,
      coordinate_matrix_2 (EvenAutomorphicFunctionConditions *ᵥ omega (t i) (l i) (s i) (r i) δ) * (EvenAutomorphicFunctionConditions * X) =
        EvenAutomorphicFunctionConditions * (coordinate_matrix_2 (omega (t i) (l i) (s i) (r i) δ) * X) := by
    intro X; rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
  have h_loc_3835 : ∀ X : Matrix (Fin 3) (Fin 3) K, rational_matrix_algebra_condition_1 * (Mi * X) = X := by
    intro X; rw [← Matrix.mul_assoc, hNM, Matrix.one_mul]
  show (CompatibleLevelCorrespondences * EvenAutomorphicFunctionConditions * rational_matrix_algebra_condition_1).map δ = δ (l k) • (residue_matrix_condition_6.M.parameter_matrix_3 (l k) * (CompatibleLevelCorrespondences * EvenAutomorphicFunctionConditions * rational_matrix_algebra_condition_1)) -
    δ (l i) • (CompatibleLevelCorrespondences * EvenAutomorphicFunctionConditions * rational_matrix_algebra_condition_1 * residue_matrix_condition_6.M.parameter_matrix_3 (l i))
  rw [derivation_matrix_mul_1, derivation_matrix_mul_1, derivation_matrix_of_equiv, h_loc_1758, hk, hi]
  simp only [Matrix.mul_zero, add_zero, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_neg, hcomm', h_loc_3835, hMN, Matrix.mul_one]
  abel

end h_arg_11325

end IntegralElements_3

end AnalyticFieldExtensions_1.S

namespace AnalyticFieldExtensions_1.S

namespace IntegralElements_3

section h_arg_11493

open Matrix

theorem finitely_generated_over_intermediate_field {C L K : Type} [Field C] [Field L] [Field K] [Algebra C L] [Algebra C K]
    [Algebra L K] [IsScalarTower C L K] (h : (⊤ : IntermediateField C K).FG) :
    (⊤ : IntermediateField L K).FG := by
  haveI : Algebra.EssFiniteType C K := IntermediateField.fg_top_iff.mp h
  haveI : Algebra.EssFiniteType L K := Algebra.EssFiniteType.of_comp C L K
  exact IntermediateField.fg_top L K

theorem finite_of_fg_of_algebraic {L K : Type} [Field L] [Field K] [Algebra L K]
    (hfg : (⊤ : IntermediateField L K).FG) (halg : Algebra.IsAlgebraic L K) : Module.Finite L K := by
  obtain ⟨T, hT⟩ := hfg
  haveI : FiniteDimensional L (IntermediateField.adjoin L (T : Set K)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (halg.isAlgebraic x).isIntegral
  exact Module.Finite.equiv
    ((IntermediateField.equivOfEq hT).trans IntermediateField.topEquiv).toLinearEquiv

theorem algebraic_of_intermediate_le {C K : Type} [Field C] [Field K] [Algebra C K] {exists_integral_lift_of_integer : IntermediateField C K}
    (decode_assignment : IntermediateField C K) (L' : IntermediateField exists_integral_lift_of_integer K) (hle : ∀ y ∈ decode_assignment, y ∈ L')
    [Algebra.IsAlgebraic decode_assignment K] : Algebra.IsAlgebraic L' K := by
  let f : decode_assignment →+* L' :=
    { toFun := fun y => ⟨y.1, hle y.1 y.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  letI : Algebra decode_assignment L' := f.toAlgebra
  haveI : IsScalarTower decode_assignment L' K := IsScalarTower.of_algebraMap_eq fun y => rfl
  exact Algebra.IsAlgebraic.extendScalars (R := decode_assignment)
    (fun a b hab => Subtype.ext (congrArg Subtype.val hab :))

theorem exists_intermediate_erase_transcendental {C K : Type} [Field C] [Field K] [Algebra C K]
    (hfg : (⊤ : IntermediateField C K).FG) (A : Set K) (hA : AlgebraicIndepOn C id A) (x : K)
    (hx : x ∈ A) :
    ∃ exists_integral_lift_of_integer : IntermediateField C K, A \ {x} ⊆ exists_integral_lift_of_integer ∧ Transcendental exists_integral_lift_of_integer x ∧
      Module.Finite (IntermediateField.adjoin exists_integral_lift_of_integer {x}) K ∧ (⊤ : IntermediateField exists_integral_lift_of_integer K).FG := by
  obtain ⟨B, hAB, hB⟩ := exists_isTranscendenceBasis_superset hA
  have hxB : x ∈ B := hAB hx
  refine ⟨IntermediateField.adjoin C (B \ {x}), ?_, ?_, ?_, finitely_generated_over_intermediate_field hfg⟩
  · exact fun y hy => IntermediateField.subset_adjoin C _ ⟨hAB hy.1, hy.2⟩
  · rw [IntermediateField.transcendental_adjoin_iff]
    have h1 := hB.1.transcendental_adjoin (s := {b : B | b.1 ≠ x}) (i := ⟨x, hxB⟩) (by simp)
    have h_loc_4613 : (Subtype.val '' {b : B | b.1 ≠ x} : Set K) = B \ {x} := by
      ext y
      constructor
      · rintro ⟨b, hb, rfl⟩; exact ⟨b.2, hb⟩
      · rintro ⟨h_mem_824, hyx⟩; exact ⟨⟨y, h_mem_824⟩, hyx, rfl⟩
    rw [h_loc_4613] at h1
    exact h1
  · set exists_integral_lift_of_integer := IntermediateField.adjoin C (B \ {x})
    set L' := IntermediateField.adjoin exists_integral_lift_of_integer ({x} : Set K)
    haveI : Algebra.IsAlgebraic (IntermediateField.adjoin C B) K := by
      have := hB.isAlgebraic_field
      rwa [Subtype.range_coe] at this
    have hle : ∀ y ∈ IntermediateField.adjoin C B, y ∈ L' := by
      intro y hy
      have : y ∈ L'.restrictScalars C := by
        rw [IntermediateField.adjoin_adjoin_left]
        exact IntermediateField.adjoin.mono C _ _ (Set.subset_sdiff_union _ _) hy
      exact this
    haveI := algebraic_of_intermediate_le (IntermediateField.adjoin C B) L' hle
    exact finite_of_fg_of_algebraic (finitely_generated_over_intermediate_field (L := L') (finitely_generated_over_intermediate_field (L := exists_integral_lift_of_integer) hfg)) inferInstance

theorem exists_specialization_of_algebraic_indep (h_le_8729 : intermediate_field_polynomial_bound_4) {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K]
    (hfg : (⊤ : IntermediateField C K).FG) (A : Set K) (hA : AlgebraicIndepOn C id A) (x : K)
    (hx : x ∈ A) (h0 : x ≠ 0) (h1 : x ≠ 1) :
    ∃ (exists_integral_lift_of_integer : IntermediateField C K) (_ : CharZero exists_integral_lift_of_integer) (exists_continuous_polynomial_divided_difference : Derivation exists_integral_lift_of_integer K K),
      (∀ y ∈ A, y ≠ x → exists_continuous_polynomial_divided_difference y = 0) ∧ exists_continuous_polynomial_divided_difference x = 1 ∧ residue_matrix_condition_6.M.SmoothHomogeneousPresentation x exists_continuous_polynomial_divided_difference x := by
  obtain ⟨exists_integral_lift_of_integer, hsub, trace_bound_of_entry_bounds, hfin, hfg'⟩ := exists_intermediate_erase_transcendental hfg A hA x hx
  haveI hcz : CharZero exists_integral_lift_of_integer :=
    ⟨fun a b hab => Nat.cast_injective (R := K) (by simpa using congrArg Subtype.val hab)⟩
  obtain ⟨exists_continuous_polynomial_divided_difference, h_diff_20⟩ := h_le_8729 exists_integral_lift_of_integer K hfg' x trace_bound_of_entry_bounds
  refine ⟨exists_integral_lift_of_integer, hcz, exists_continuous_polynomial_divided_difference, fun y hy hyx => ?_, h_diff_20, trace_bound_of_entry_bounds, hfin, by rw [h_diff_20]; exact one_ne_zero, h0, h1⟩
  have hyk : y ∈ exists_integral_lift_of_integer := hsub ⟨hy, hyx⟩
  have := exists_continuous_polynomial_divided_difference.map_algebraMap ⟨y, hyk⟩
  simpa using this

theorem pair_rank_le_one_of_dependence {C K : Type} [Field C] [Field K] [Algebra C K] (a b : K)
    (h : a ≠ b → ¬ AlgebraicIndepOn C id ({a, b} : Set K)) : exi_111 C ({a, b} : Set K) ≤ 1 := by
  by_cases hab : a = b
  · subst hab
    rw [Set.pair_eq_singleton]
    exact (Matroid.eRk_le_encard _ _).trans (by simp)
  · have hfin : ({a, b} : Set K).Finite := Set.toFinite _
    have hni : ¬ (AlgebraicIndependent.matroid C K).Indep {a, b} := h hab
    rw [Matroid.indep_iff_eRk_eq_encard_of_finite hfin, Set.encard_pair hab] at hni
    have hle : exi_111 C ({a, b} : Set K) ≤ 2 :=
      (Matroid.eRk_le_encard _ _).trans_eq (Set.encard_pair hab)
    have hlt : exi_111 C ({a, b} : Set K) < 2 := lt_of_le_of_ne hle hni
    rwa [← one_add_one_eq_two, ENat.lt_add_one_iff ENat.one_ne_top] at hlt

end h_arg_11493

end IntegralElements_3

end AnalyticFieldExtensions_1.S

namespace AnalyticFieldExtensions_1.S

namespace IntegralElements_3

section h_arg_7823

open Matrix

variable {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

theorem ternary_mul_vec_first (t s r : K) (y : Fin 3 → K) :
    (ternary_parameter_matrix t s r *ᵥ y) 0 = (y 0 + t * y 1 + t ^ 2 * y 2) / s := by
  simp [ternary_parameter_matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem ternary_transition_entry (h_le_2638 : ternary_matrix_det_eq_half) (h_loc_16653 : ternary_transform_quadratic_vector) {ι : Type} (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C))
    (t s r : ι → K) (i k : ι) (hsi : s i ≠ 0) :
    ternary_coordinate_matrix θ t s r i k 0 2 =
      (s i)⁻¹ * (ternary_parameter_matrix (t k) (s k) (r k) *ᵥ (matrix_of_linear_equiv θ *ᵥ ![t i ^ 2, -2 * t i, 1])) 0 := by
  have dif_105 : IsUnit (ternary_parameter_matrix (t i) (s i) (r i)).det := by
    rw [h_le_2638 K (t i) (s i) (r i) hsi]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hNM := Matrix.nonsing_inv_mul _ dif_105
  have hw := h_loc_16653 K (t i) (s i) (r i) hsi
  have hN : (ternary_parameter_matrix (t i) (s i) (r i))⁻¹ *ᵥ ![0, 0, 1] = (s i)⁻¹ • ![t i ^ 2, -2 * t i, 1] := by
    have h1 : (ternary_parameter_matrix (t i) (s i) (r i))⁻¹ *ᵥ ![0, 0, s i] = ![t i ^ 2, -2 * t i, 1] := by
      rw [← hw]
      unfold ternary_coordinate_transform
      rw [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]
    have spe_100 : (![0, 0, 1] : Fin 3 → K) = (s i)⁻¹ • ![0, 0, s i] := by
      funext j; fin_cases j <;> simp [hsi]
    rw [spe_100, Matrix.mulVec_smul, h1]
  have hcol : ternary_coordinate_matrix θ t s r i k 0 2 = (ternary_coordinate_matrix θ t s r i k *ᵥ ![0, 0, 1]) 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hcol, ternary_coordinate_matrix, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hN, Matrix.mulVec_smul,
    Matrix.mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul]

theorem single_one_ne_zero_1 : (Pi.single 0 (1 : C) : Fin 3 → C) ≠ 0 := by
  intro h
  have := congrFun h 0
  simp at this

theorem matrix_first_column_apply (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (j : Fin 3) :
    LinearMap.toMatrix' θ.toLinearMap j 0 = θ (Pi.single 0 (1 : C) : Fin 3 → C) j := by
  rw [LinearMap.toMatrix'_apply]
  rfl

theorem quadratic_transform_expansion (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (inu_100 integer_matrix_certificate_spec : K) (exists_spanning_coordinates : Transcendental C integer_matrix_certificate_spec)
    (eva_108 : inu_100 ≠ integer_matrix_certificate_spec)
    (hrel : (matrix_of_linear_equiv θ *ᵥ ![inu_100 ^ 2, -2 * inu_100, 1]) 0 + integer_matrix_certificate_spec * (matrix_of_linear_equiv θ *ᵥ ![inu_100 ^ 2, -2 * inu_100, 1]) 1 +
      integer_matrix_certificate_spec ^ 2 * (matrix_of_linear_equiv θ *ᵥ ![inu_100 ^ 2, -2 * inu_100, 1]) 2 = 0) :
    ¬ AlgebraicIndepOn C id ({inu_100, integer_matrix_certificate_spec} : Set K) := by
  intro hind
  have hnot : inu_100 ∉ ({integer_matrix_certificate_spec} : Set K) := eva_108
  obtain ⟨_, trace_bound_of_entry_bounds⟩ := (AlgebraicIndepOn.insert_iff hnot).mp hind
  rw [Set.image_id] at trace_bound_of_entry_bounds
  let φ : Fin 3 → K := fun a => matrix_of_linear_equiv θ 0 a + integer_matrix_certificate_spec * matrix_of_linear_equiv θ 1 a + integer_matrix_certificate_spec ^ 2 * matrix_of_linear_equiv θ 2 a
  have hmem : ∀ (j a : Fin 3), matrix_of_linear_equiv (K := K) θ j a ∈ Algebra.adjoin C ({integer_matrix_certificate_spec} : Set K) :=
    fun j a => Subalgebra.algebraMap_mem _ _
  have h_measurable_26 : integer_matrix_certificate_spec ∈ Algebra.adjoin C ({integer_matrix_certificate_spec} : Set K) := Algebra.subset_adjoin rfl
  have h_mem_2311 : ∀ a, φ a ∈ Algebra.adjoin C ({integer_matrix_certificate_spec} : Set K) := fun a =>
    add_mem (add_mem (hmem 0 a) (mul_mem h_measurable_26 (hmem 1 a))) (mul_mem (pow_mem h_measurable_26 2) (hmem 2 a))
  have h_loc_22248 : φ 0 * inu_100 ^ 2 + (-2 * φ 1) * inu_100 + φ 2 = 0 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hrel
    simp only [φ]
    linear_combination hrel
  let b : Fin 3 → K := ![φ 0, -(φ 1 + φ 1), φ 2]
  have h_exists_139 : ∀ j, b j ∈ Algebra.adjoin C ({integer_matrix_certificate_spec} : Set K) := by
    intro j
    fin_cases j
    · exact h_mem_2311 0
    · exact neg_mem (add_mem (h_mem_2311 1) (h_mem_2311 1))
    · exact h_mem_2311 2
  let a : Fin 3 → Algebra.adjoin C ({integer_matrix_certificate_spec} : Set K) := fun j => ⟨b j, h_exists_139 j⟩
  let p : Polynomial (Algebra.adjoin C ({integer_matrix_certificate_spec} : Set K)) :=
    Polynomial.C (a 0) * Polynomial.X ^ 2 + Polynomial.C (a 1) * Polynomial.X +
      Polynomial.C (a 2)
  have hp2 : p.coeff 2 = a 0 := by
    simp [p, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  have ha0 : a 0 ≠ 0 := by
    intro h0
    have h_le_170 : φ 0 = 0 := congrArg Subtype.val h0
    set Θ := LinearMap.toMatrix' θ.toLinearMap with hΘ
    let q : Polynomial C := Polynomial.C (Θ 0 0) + Polynomial.C (Θ 1 0) * Polynomial.X +
      Polynomial.C (Θ 2 0) * Polynomial.X ^ 2
    have hq : Polynomial.aeval integer_matrix_certificate_spec q = φ 0 := by
      simp [q, φ, matrix_of_linear_equiv, hΘ]
      ring
    have tan_101 : q = 0 := by
      by_contra tan_101
      exact exists_spanning_coordinates ⟨q, tan_101, hq.trans h_le_170⟩
    have c0 : Θ 0 0 = 0 := by
      have := congrArg (fun f => Polynomial.coeff f 0) tan_101
      simpa [q, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using this
    have c1 : Θ 1 0 = 0 := by
      have := congrArg (fun f => Polynomial.coeff f 1) tan_101
      simpa [q, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using this
    have c2 : Θ 2 0 = 0 := by
      have := congrArg (fun f => Polynomial.coeff f 2) tan_101
      simpa [q, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using this
    apply single_one_ne_zero_1 (C := C)
    apply θ.injective
    rw [map_zero]
    funext j
    fin_cases j
    · rw [← matrix_first_column_apply]; exact c0
    · rw [← matrix_first_column_apply]; exact c1
    · rw [← matrix_first_column_apply]; exact c2
  have hp0 : p ≠ 0 := fun h => ha0 (by rw [← hp2, h, Polynomial.coeff_zero])
  have heval : Polynomial.aeval inu_100 p = 0 := by
    simp only [p, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
      Subalgebra.algebraMap_eq]
    change φ 0 * inu_100 ^ 2 + -(φ 1 + φ 1) * inu_100 + φ 2 = 0
    linear_combination h_loc_22248
  exact trace_bound_of_entry_bounds ⟨p, hp0, heval⟩

theorem matrix_of_equiv_base_change (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) : matrix_of_linear_equiv (K := K) θ ≠ 0 := by
  intro h
  have e := linear_equiv_matrix_mul_vec (K := K) θ (Pi.single 0 (1 : C) : Fin 3 → C)
  rw [h, Matrix.zero_mulVec] at e
  apply single_one_ne_zero_1 (C := C)
  apply θ.injective
  rw [map_zero]
  funext j
  have := congrFun e j
  simp only [Pi.zero_apply] at this
  exact (algebraMap C K).injective (by rw [← this, Pi.zero_apply, map_zero])

end h_arg_7823

end IntegralElements_3

open IntegralElements_3 Matrix in
theorem lie_comparison_of_field_estimates (h_le_8729 : intermediate_field_polynomial_bound_4) (h_le_2638 : ternary_matrix_det_eq_half) (h_loc_16653 : ternary_transform_quadratic_vector) (h_loc_12920 : field_polynomial_condition) : LieComparisonWitness := by
  intro C K _ _ _ _ _ _ ι _ t l s r LieDirectSumDecomposition hs hU i k _ θ hθ h_le_7363
  classical
  have has_deriv_at_radial_eval := relation_eq_span_initial_terms h_le_2638 h_loc_12920 hs hU i k θ hθ h_le_7363
  have h_loc_5550 : AlgebraicIndepOn C id ({l i} : Set K) :=
    (algebraicIndependent_singleton_iff (⟨l i, rfl⟩ : ({l i} : Set K))).mpr (hs.transcendental_coord i)
  constructor
  · apply pair_rank_le_one_of_dependence
    intro htne hind
    obtain ⟨exists_integral_lift_of_integer, _, exists_continuous_polynomial_divided_difference, _, _, h_loc_4613⟩ :=
      exists_specialization_of_algebraic_indep h_le_8729 hs.fg {l i} h_loc_5550 (l i) rfl (hs.coeff_ne_zero_1 i) (hs.coeff_ne_one i)
    have hM2 := residue_matrix_condition_6.M.modular_lie_word_functionals exists_integral_lift_of_integer K (l i) exists_continuous_polynomial_divided_difference (l i) (l k) h_loc_4613 (hs.coeff_ne_zero_1 k) (hs.coeff_ne_one k)
      (ternary_coordinate_matrix θ t s r i k) (has_deriv_at_radial_eval (exists_continuous_polynomial_divided_difference.restrictScalars C))
    rw [ternary_transition_entry h_le_2638 h_loc_16653 θ t s r i k (hs.section_ne_zero_of_interpolation i), ternary_mul_vec_first] at hM2
    have hrel := (mul_eq_zero.mp hM2).resolve_left (inv_ne_zero (hs.section_ne_zero_of_interpolation i))
    have h_loc_22248 := (div_eq_zero_iff.mp hrel).resolve_right (hs.section_ne_zero_of_interpolation k)
    exact quadratic_transform_expansion θ (t i) (t k) (hs.transcendental_family k) htne h_loc_22248 hind
  · apply pair_rank_le_one_of_dependence
    intro h_ne_zero_618 hind
    obtain ⟨exists_integral_lift_of_integer, _, exists_continuous_polynomial_divided_difference, h_loc_5765, h_arg_10765, h_loc_4613⟩ :=
      exists_specialization_of_algebraic_indep h_le_8729 hs.fg {l i, l k} hind (l k) (by simp) (hs.coeff_ne_zero_1 k) (hs.coeff_ne_one k)
    have hli : exists_continuous_polynomial_divided_difference (l i) = 0 := h_loc_5765 (l i) (by simp) h_ne_zero_618
    have hE := has_deriv_at_radial_eval (exists_continuous_polynomial_divided_difference.restrictScalars C)
    simp only [Derivation.restrictScalars_apply, hli, h_arg_10765, zero_smul, sub_zero, one_smul,
      Derivation.coe_restrictScalars] at hE
    have hMk : IsUnit (ternary_parameter_matrix (t k) (s k) (r k)).det := by
      rw [h_le_2638 K (t k) (s k) (r k) (hs.section_ne_zero_of_interpolation k)]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    have h_loc_12217 : IsUnit (ternary_parameter_matrix (t i) (s i) (r i)).det := by
      rw [h_le_2638 K (t i) (s i) (r i) (hs.section_ne_zero_of_interpolation i)]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    obtain ⟨c, hc⟩ : ∃ c, (fun a => ternary_coordinate_matrix θ t s r i k a c) ≠ 0 := by
      by_contra szp_100
      push_neg at szp_100
      have h_loc_9102 : ternary_coordinate_matrix θ t s r i k = 0 := by
        ext a c
        exact congrFun (szp_100 c) a
      apply matrix_of_equiv_base_change (K := K) θ
      have e : (ternary_parameter_matrix (t k) (s k) (r k))⁻¹ * ternary_coordinate_matrix θ t s r i k * ternary_parameter_matrix (t i) (s i) (r i) =
          matrix_of_linear_equiv θ := by
        rw [ternary_coordinate_matrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hMk,
          Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h_loc_12217, Matrix.mul_one]
      rw [← e, h_loc_9102, Matrix.mul_zero, Matrix.zero_mul]
    apply residue_matrix_condition_6.M.modular_analytic_index exists_integral_lift_of_integer K (l k) exists_continuous_polynomial_divided_difference (l k) h_loc_4613 _ hc
    apply Matrix.det_eq_zero_of_column_eq_zero 1
    intro a
    have e := congrFun (congrFun hE a) c
    simp only [Matrix.map_apply] at e
    show exists_continuous_polynomial_divided_difference (ternary_coordinate_matrix θ t s r i k a c) -
      exists_continuous_polynomial_divided_difference (l k) * (residue_matrix_condition_6.M.parameter_matrix_3 (l k) *ᵥ fun a => ternary_coordinate_matrix θ t s r i k a c) a = 0
    rw [e, h_arg_10765, one_mul, Matrix.mul_apply]
    simp [Matrix.mulVec, dotProduct]

end AnalyticFieldExtensions_1.S

namespace AnalyticFieldExtensions_1.S

namespace IntegralElements_3

section obs_100

open Matrix

theorem alternating_expression_self {R : Type} [CommRing R] (p : Fin 3 → R) : exists_integral_commutator_expansion p p = 0 := by
  funext j; fin_cases j <;> simp [exists_integral_commutator_expansion] <;> ring

theorem bracket_linear_combinations {R : Type} [CommRing R] (a b c d : R) (x y : Fin 3 → R) :
    exists_integral_commutator_expansion (a • x + b • y) (c • x + d • y) = (a * d - b * c) • exists_integral_commutator_expansion x y := by
  funext j; fin_cases j <;> simp [exists_integral_commutator_expansion] <;> ring

theorem bracket_smul_left {R : Type} [CommRing R] (c : R) (p q : Fin 3 → R) : exists_integral_commutator_expansion (c • p) q = c • exists_integral_commutator_expansion p q := by
  funext j; fin_cases j <;> simp [exists_integral_commutator_expansion] <;> ring

theorem bracket_smul_right {R : Type} [CommRing R] (c : R) (p q : Fin 3 → R) : exists_integral_commutator_expansion p (c • q) = c • exists_integral_commutator_expansion p q := by
  funext j; fin_cases j <;> simp [exists_integral_commutator_expansion] <;> ring

theorem exists_common_bracket_eigenvector {C : Type} [Field C] (P : Submodule C (Fin 3 → C)) (hP : P ≠ ⊤)
    (h_loc_19016 : ∀ p ∈ P, ∀ p' ∈ P, exists_integral_commutator_expansion p p' ∈ P) :
    ∃ q : Fin 3 → C, q ≠ 0 ∧ ∀ p ∈ P, ∃ c : C, exists_integral_commutator_expansion p q = c • q := by
  classical
  by_cases hab : ∀ p ∈ P, ∀ p' ∈ P, exists_integral_commutator_expansion p p' = 0
  · by_cases h0 : P = ⊥
    · refine ⟨Pi.single 0 1, fun h => by simpa using congrFun h 0, fun p hp => ⟨0, ?_⟩⟩
      rw [h0, Submodule.mem_bot] at hp
      subst hp
      funext j; fin_cases j <;> simp [exists_integral_commutator_expansion]
    · obtain ⟨q, hq, tan_101⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
      exact ⟨q, tan_101, fun p hp => ⟨0, by rw [hab p hp q hq, zero_smul]⟩⟩
  · push_neg at hab
    obtain ⟨p1, hp1, p2, hp2, hq⟩ := hab
    have hli : LinearIndependent C ![p1, p2] := by
      rw [LinearIndependent.pair_iff]
      intro a b h_loc_2765
      by_contra eva_108
      apply hq
      rcases not_and_or.mp eva_108 with ha | hb
      · have e : p1 = (-(b / a)) • p2 := by
          have : a • p1 = -(b • p2) := eq_neg_of_add_eq_zero_left h_loc_2765
          rw [neg_smul, div_eq_inv_mul, mul_smul, ← smul_neg, ← this, smul_smul,
            inv_mul_cancel₀ ha, one_smul]
        rw [e, bracket_smul_left, alternating_expression_self, smul_zero]
      · have e : p2 = (-(a / b)) • p1 := by
          have : b • p2 = -(a • p1) := eq_neg_of_add_eq_zero_right h_loc_2765
          rw [neg_smul, div_eq_inv_mul, mul_smul, ← smul_neg, ← this, smul_smul,
            inv_mul_cancel₀ hb, one_smul]
        rw [e, bracket_smul_right, alternating_expression_self, smul_zero]
    have hle : Submodule.span C (Set.range ![p1, p2]) ≤ P := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · exact hp1
      · exact hp2
    have hfr : Module.finrank C (Submodule.span C (Set.range ![p1, p2])) = 2 := by
      rw [finrank_span_eq_card hli]; simp
    have hlt : Module.finrank C P < 3 := by
      have := Submodule.finrank_lt hP
      simpa using this
    have heq : Submodule.span C (Set.range ![p1, p2]) = P :=
      Submodule.eq_of_le_of_finrank_le hle (by omega)
    have hmem : ∀ p ∈ P, ∃ a b : C, p = a • p1 + b • p2 := by
      intro p hp
      rw [← heq, Submodule.mem_span_range_iff_exists_fun] at hp
      obtain ⟨c, hc⟩ := hp
      refine ⟨c 0, c 1, ?_⟩
      rw [← hc, Fin.sum_univ_two]
      rfl
    obtain ⟨c, d, hcd⟩ := hmem _ (h_loc_19016 p1 hp1 p2 hp2)
    refine ⟨exists_integral_commutator_expansion p1 p2, hq, fun p hp => ?_⟩
    obtain ⟨a, b, hab⟩ := hmem p hp
    refine ⟨a * d - b * c, ?_⟩
    conv_lhs => rw [hab, hcd]
    rw [bracket_linear_combinations]

variable {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

theorem derivation_mul_vec_constant (δ : Derivation C K K) (M : Matrix (Fin 3) (Fin 3) K) (q : Fin 3 → C) :
    (fun a => δ ((M *ᵥ fun j => algebraMap C K (q j)) a)) =
      M.map δ *ᵥ fun j => algebraMap C K (q j) := by
  funext a
  simp [Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, mul_comm]

end obs_100

end IntegralElements_3

open IntegralElements_3 Matrix in
theorem arithmetic_bound_of_field_estimates (h_le_8729 : intermediate_field_polynomial_bound_4) (h_le_2638 : ternary_matrix_det_eq_half) (h_loc_12920 : field_polynomial_condition) (h_lt_978 : intermediate_field_relation_condition_7) : obs_100 := by
  intro C K _ _ _ _ _ _ ι _ t l s r LieDirectSumDecomposition hs hU i q
  classical
  by_contra hno
  push_neg at hno
  set P := (linear_relation_space C t l s r).map (LinearMap.proj i)
  have hP : P ≠ ⊤ := by
    intro htop
    have : q ∈ P := by rw [htop]; trivial
    obtain ⟨h, hh, hhi⟩ := Submodule.mem_map.mp this
    exact hno h hh hhi
  have h_mem_642 : ∀ p ∈ P, ∀ p' ∈ P, exists_integral_commutator_expansion p p' ∈ P := by
    intro p hp p' hp'
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hp
    obtain ⟨v, wed_100, rfl⟩ := Submodule.mem_map.mp hp'
    exact Submodule.mem_map.mpr ⟨combine_triples u v, h_lt_978 C K ι t l s r LieDirectSumDecomposition hs u hu v wed_100, rfl⟩
  obtain ⟨q0, tan_101, hnorm⟩ := exists_common_bracket_eigenvector P hP h_mem_642
  set Q : Fin 3 → K := fun j => algebraMap C K (q0 j) with hQ
  have ring_hom_ext_of_surjective_mod : ∀ v ∈ triple_coordinate_subspace C t l s r, ∃ c : K, exists_integral_commutator_expansion (v i) Q = c • Q := by
    intro v wed_100
    rw [hU] at wed_100
    induction wed_100 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨c, hc⟩ := hnorm (u i) (Submodule.mem_map.mpr ⟨u, hu, rfl⟩)
      refine ⟨algebraMap C K c, ?_⟩
      show exists_integral_commutator_expansion (fun j => algebraMap C K (u i j)) Q = _
      rw [hQ, map_commutator_expansion, hc]
      funext j
      simp
    | zero => exact ⟨0, by rw [Pi.zero_apply, bracket_zero_left, zero_smul]⟩
    | add x y _ _ hx hy =>
      obtain ⟨c1, h1⟩ := hx
      obtain ⟨c2, h2⟩ := hy
      exact ⟨c1 + c2, by rw [Pi.add_apply, commutator_add_left, h1, h2, add_smul]⟩
    | smul a x _ hx =>
      obtain ⟨c1, h1⟩ := hx
      exact ⟨a * c1, by rw [Pi.smul_apply, commutator_smul_left, h1, smul_smul]⟩
  have h_loc_5550 : AlgebraicIndepOn C id ({l i} : Set K) :=
    (algebraicIndependent_singleton_iff (⟨l i, rfl⟩ : ({l i} : Set K))).mpr (hs.transcendental_coord i)
  obtain ⟨exists_integral_lift_of_integer, _, exists_continuous_polynomial_divided_difference, _, h_arg_10765, h_loc_4613⟩ :=
    exists_specialization_of_algebraic_indep h_le_8729 hs.fg {l i} h_loc_5550 (l i) rfl (hs.coeff_ne_zero_1 i) (hs.coeff_ne_one i)
  set δ := exists_continuous_polynomial_divided_difference.restrictScalars C
  obtain ⟨c, hc⟩ := ring_hom_ext_of_surjective_mod (derivation_triples t l s r δ) (Submodule.subset_span ⟨δ, rfl⟩)
  set M := ternary_parameter_matrix (t i) (s i) (r i)
  set n := M *ᵥ Q
  have dif_105 : IsUnit M.det := by
    rw [h_le_2638 K (t i) (s i) (r i) (hs.section_ne_zero_of_interpolation i)]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have form_nonneg_of_mem : n ≠ 0 := by
    intro h0
    apply tan_101
    have : Q = 0 := by
      rw [← Matrix.one_mulVec Q, ← Matrix.nonsing_inv_mul _ dif_105, ← Matrix.mulVec_mulVec]
      show M⁻¹ *ᵥ n = 0
      rw [h0, Matrix.mulVec_zero]
    funext j
    exact (algebraMap C K).injective (by rw [Pi.zero_apply, map_zero]; exact congrFun this j)
  have hdn : (fun a => exists_continuous_polynomial_divided_difference (n a)) = residue_matrix_condition_6.M.parameter_matrix_3 (l i) *ᵥ n + c • n := by
    have e1 := derivation_mul_vec_constant δ M q0
    have e2 := h_loc_12920 C K (t i) (l i) (s i) (r i) δ (hs.section_ne_zero_of_interpolation i) (hs.coeff_ne_zero_1 i) (hs.coeff_ne_one i)
    have h_loc_24801 : δ (l i) = 1 := h_arg_10765
    change (fun a => δ (n a)) = _
    rw [e1, e2, h_loc_24801, one_smul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      matrix_mul_vec_eq_bilinear_product]
    have hω : derivation_triples t l s r δ i = omega (t i) (l i) (s i) (r i) δ := rfl
    rw [← hω, hc, Matrix.mulVec_smul]
  have hcol : ∀ a, residue_matrix_condition_6.M.derivation_matrix_1 exists_continuous_polynomial_divided_difference (l i) n a 1 = c * residue_matrix_condition_6.M.derivation_matrix_1 exists_continuous_polynomial_divided_difference (l i) n a 0 := by
    intro a
    show exists_continuous_polynomial_divided_difference (n a) - exists_continuous_polynomial_divided_difference (l i) * (residue_matrix_condition_6.M.parameter_matrix_3 (l i) *ᵥ n) a = c * n a
    rw [congrFun hdn a, h_arg_10765]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  apply residue_matrix_condition_6.M.modular_analytic_index exists_integral_lift_of_integer K (l i) exists_continuous_polynomial_divided_difference (l i) h_loc_4613 n form_nonneg_of_mem
  rw [Matrix.det_fin_three, hcol 0, hcol 1, hcol 2]
  ring

end AnalyticFieldExtensions_1.S
