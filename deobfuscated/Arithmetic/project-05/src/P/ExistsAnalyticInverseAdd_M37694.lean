module
public import P.NumberFieldCoordinateConditions_M89084

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.RationalValues_1
open Polynomial IntermediateField

namespace prime_absolute_value_condition_15

def relative_integrality_1 {K : Type*} [Field K] (S T : Subring K) (z : K) : Prop := ∃ b ∈ S, b ≠ 0 ∧ b * z ∈ T

section relative_integrality_1
variable {K : Type*} [Field K] {S T : Subring K}

theorem relative_integrality_1.weight_parity_of_finite_steps {z : K} (h : z ∈ T) : relative_integrality_1 S T z :=
  ⟨1, S.one_mem, one_ne_zero, by simpa using h⟩

theorem relative_integrality_1.mono {S' T' : Subring K} (hS : S ≤ S') (hT : T ≤ T') {z : K} (h : relative_integrality_1 S T z) :
    relative_integrality_1 S' T' z := by
  obtain ⟨b, hb, analytic_polynomial_condition_of_special_linear, hbz⟩ := h
  exact ⟨b, hS hb, analytic_polynomial_condition_of_special_linear, hT hbz⟩

theorem relative_integrality_1.add (hST : S ≤ T) {z w : K} (hz : relative_integrality_1 S T z) (hw : relative_integrality_1 S T w) :
    relative_integrality_1 S T (z + w) := by
  obtain ⟨b, hb, analytic_polynomial_condition_of_special_linear, hbz⟩ := hz
  obtain ⟨c, hc, hc0, h_loc_8932⟩ := hw
  refine ⟨b * c, S.mul_mem hb hc, mul_ne_zero analytic_polynomial_condition_of_special_linear hc0, ?_⟩
  have e : b * c * (z + w) = c * (b * z) + b * (c * w) := by ring
  rw [e]
  exact T.add_mem (T.mul_mem (hST hc) hbz) (T.mul_mem (hST hb) h_loc_8932)

theorem relative_integrality_1.mul {z w : K} (hz : relative_integrality_1 S T z) (hw : relative_integrality_1 S T w) :
    relative_integrality_1 S T (z * w) := by
  obtain ⟨b, hb, analytic_polynomial_condition_of_special_linear, hbz⟩ := hz
  obtain ⟨c, hc, hc0, h_loc_8932⟩ := hw
  refine ⟨b * c, S.mul_mem hb hc, mul_ne_zero analytic_polynomial_condition_of_special_linear hc0, ?_⟩
  have e : b * c * (z * w) = (b * z) * (c * w) := by ring
  rw [e]
  exact T.mul_mem hbz h_loc_8932

theorem relative_integrality_1.exi_104 {z : K} (hz : relative_integrality_1 S S z) : relative_integrality_1 S S z⁻¹ := by
  obtain ⟨b, hb, analytic_polynomial_condition_of_special_linear, hbz⟩ := hz
  rcases eq_or_ne z 0 with rfl | h0
  · exact relative_integrality_1.weight_parity_of_finite_steps (by simp)
  · refine ⟨b * z, hbz, mul_ne_zero analytic_polynomial_condition_of_special_linear h0, ?_⟩
    rwa [mul_assoc, mul_inv_cancel₀ h0, mul_one]

theorem relative_integrality_1.adjoin_descent (hST : S ≤ T) {ι : Type*} (s : Finset ι) (g : ι → K)
    (h : ∀ i ∈ s, relative_integrality_1 S T (g i)) : ∃ b ∈ S, b ≠ 0 ∧ ∀ i ∈ s, b * g i ∈ T := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, S.one_mem, one_ne_zero, by simp⟩
  | insert j s hj ih =>
    obtain ⟨b, hb, analytic_polynomial_condition_of_special_linear, hbs⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨c, hc, hc0, hcj⟩ := h j (Finset.mem_insert_self j s)
    refine ⟨c * b, S.mul_mem hc hb, mul_ne_zero hc0 analytic_polynomial_condition_of_special_linear, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [mul_comm c b, mul_assoc]
      exact T.mul_mem (hST hb) hcj
    · rw [mul_assoc]
      exact T.mul_mem (hST hc) (hbs i hi)

end relative_integrality_1

section Indep
variable {f : BinaryPolynomial_1}

theorem eq_zero_of_comp_eq_zero_1 (hd : 1 ≤ f.natDegree) {a : BinaryPolynomial_1} (h : a.comp f = 0) : a = 0 := by
  rcases comp_eq_zero_iff.1 h with h | ⟨-, h⟩
  · exact h
  · have := congrArg natDegree h
    rw [natDegree_C] at this
    omega

theorem comp_power_sum_eq_zero (hf : f.Monic) (hd : 1 ≤ f.natDegree) (a : Fin f.natDegree → BinaryPolynomial_1)
    (h : ∑ j, (a j).comp f * X ^ (j : ℕ) = 0) : ∀ j, a j = 0 := by
  classical
  by_contra eva_108
  push Not at eva_108
  have hs : (Finset.univ.filter (fun j => a j ≠ 0)).Nonempty := by
    obtain ⟨j, hj⟩ := eva_108
    exact ⟨j, by simp [hj]⟩
  obtain ⟨eventually_eq_of_equal_invariants, hj0, hmax⟩ := (Finset.univ.filter (fun j => a j ≠ 0)).exists_max_image
    (fun j => (a j).natDegree * f.natDegree + j) hs
  have h_loc_21538 : a eventually_eq_of_equal_invariants ≠ 0 := (Finset.mem_filter.1 hj0).2
  have exists_weighted_homogeneous_monic_relation : ∀ j, a j ≠ 0 →
      ((a j).comp f * X ^ (j : ℕ)).natDegree = (a j).natDegree * f.natDegree + j := by
    intro j hj
    have hc : (a j).comp f ≠ 0 := fun h' => hj (eq_zero_of_comp_eq_zero_1 hd h')
    rw [natDegree_mul_X_pow _ hc, natDegree_comp]
  have orbit_height : ∀ (n : ℕ) (j : Fin f.natDegree), (n * f.natDegree + j) % f.natDegree = j := by
    intro n j
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have key := congrArg (fun p => p.coeff ((a eventually_eq_of_equal_invariants).natDegree * f.natDegree + eventually_eq_of_equal_invariants)) h
  simp only [finsetSum_coeff, coeff_zero] at key
  rw [Finset.sum_eq_single eventually_eq_of_equal_invariants] at key
  · rw [coeff_mul_X_pow, ← natDegree_comp] at key
    have hlc : ((a eventually_eq_of_equal_invariants).comp f).leadingCoeff = (a eventually_eq_of_equal_invariants).leadingCoeff := by
      rw [leadingCoeff_comp (by omega), hf.leadingCoeff, one_pow, mul_one]
    have h0 : (a eventually_eq_of_equal_invariants).leadingCoeff = 0 := by rw [← hlc]; exact key
    exact h_loc_21538 (leadingCoeff_eq_zero.1 h0)
  · intro j _ hj
    by_cases haj : a j = 0
    · simp [haj]
    · apply coeff_eq_zero_of_natDegree_lt
      rw [exists_weighted_homogeneous_monic_relation j haj]
      have h1 := hmax j (by simp [haj])
      have h2 : (a j).natDegree * f.natDegree + j ≠ (a eventually_eq_of_equal_invariants).natDegree * f.natDegree + eventually_eq_of_equal_invariants := by
        intro heq
        apply hj
        ext
        have := congrArg (· % f.natDegree) heq
        simp only [orbit_height] at this
        exact this
      omega
  · simp

end Indep

section Setup
variable (f : BinaryPolynomial_1)

def intermediate_subring_1 : Subring E := ((algebraMap BinaryPolynomial_1 E).comp ((compRingHom f).comp (mapRingHom C))).range

def intermediate_subring : Subring E := ((algebraMap BinaryPolynomial_1 E).comp (compRingHom f)).range

def integral_element_subring : Subring E := (algebraMap BinaryPolynomial_1 E).range

theorem base_subfield_le_binary_field : intermediate_subring_1 f ≤ intermediate_subring f := by
  rintro _ ⟨r, rfl⟩
  exact ⟨r.map C, rfl⟩

theorem polynomial_ring_le_integral_ring : intermediate_subring f ≤ integral_element_subring := by
  rintro _ ⟨r, rfl⟩
  exact ⟨r.comp f, rfl⟩

theorem polynomial_ring_le_intermediate_field : intermediate_subring_1 f ≤ integral_element_subring :=
  (base_subfield_le_binary_field f).trans (polynomial_ring_le_integral_ring f)

theorem map_double_const (q : ℚ) : algebraMap BinaryPolynomial_1 E (C (C q)) = algebraMap ℚ E q := by
  exact RingHom.congr_fun (RingHom.ext_rat ((algebraMap BinaryPolynomial_1 E).comp ((C : ℚ[X] →+* BinaryPolynomial_1).comp C))
    (algebraMap ℚ E)) q

theorem mem_adjoin_of_mem_polynomial_ring {z : E} (hz : z ∈ intermediate_subring_1 f) : z ∈ ℚ⟮ι f⟯ := by
  obtain ⟨r, rfl⟩ := hz
  induction r using Polynomial.induction_on' with
  | add p q hp hq => simpa using add_mem hp hq
  | monomial n q =>
    simp only [RingHom.comp_apply, coe_mapRingHom, map_monomial, coe_compRingHom, monomial_comp,
      map_mul, map_pow]
    refine mul_mem ?_ (pow_mem (mem_adjoin_simple_self ℚ (ι f)) n)
    rw [map_double_const]
    exact IntermediateField.algebraMap_mem _ q

theorem relative_integrality_of_mem_adjoin {z : E} (hz : z ∈ ℚ⟮ι f⟯) : relative_integrality_1 (intermediate_subring_1 f) (intermediate_subring_1 f) z := by
  induction hz using IntermediateField.adjoin_induction with
  | mem w hw =>
    rw [Set.mem_singleton_iff.1 hw]
    exact relative_integrality_1.weight_parity_of_finite_steps ⟨X, by simp [ι]⟩
  | algebraMap q => exact relative_integrality_1.weight_parity_of_finite_steps ⟨C q, by simp [map_double_const]⟩
  | add _ _ _ _ h1 h2 => exact h1.add le_rfl h2
  | inv _ _ h => exact h.exi_104
  | mul _ _ _ _ h1 h2 => exact h1.mul h2

theorem relative_integrality_of_adjoin_1 {z : E} (hz : z ∈ IntermediateField.adjoin (ℚ⟮ι f⟯) {ι (C X)}) :
    relative_integrality_1 (intermediate_subring f) (intermediate_subring f) z := by
  induction hz using IntermediateField.adjoin_induction with
  | mem w hw =>
    rw [Set.mem_singleton_iff.1 hw]
    exact relative_integrality_1.weight_parity_of_finite_steps ⟨C X, by simp [ι]⟩
  | algebraMap q =>
    exact (relative_integrality_of_mem_adjoin f q.2).mono (base_subfield_le_binary_field f) (base_subfield_le_binary_field f)
  | add _ _ _ _ h1 h2 => exact h1.add le_rfl h2
  | inv _ _ h => exact h.exi_104
  | mul _ _ _ _ h1 h2 => exact h1.mul h2

theorem relative_integrality_of_adjoin {z : E} (hz : z ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X), ι X}) :
    relative_integrality_1 (intermediate_subring_1 f) integral_element_subring z := by
  induction hz using Algebra.adjoin_induction with
  | mem w hw =>
    rcases hw with rfl | rfl
    · exact relative_integrality_1.weight_parity_of_finite_steps ⟨C X, rfl⟩
    · exact relative_integrality_1.weight_parity_of_finite_steps ⟨X, rfl⟩
  | algebraMap q => exact (relative_integrality_of_mem_adjoin f q.2).mono le_rfl (polynomial_ring_le_intermediate_field f)
  | add _ _ _ _ h1 h2 => exact h1.add (polynomial_ring_le_intermediate_field f) h2
  | mul _ _ _ _ h1 h2 => exact h1.mul h2

theorem map_const_mem_adjoin (h : ℚ[X]) : algebraMap BinaryPolynomial_1 E (C h) ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)} := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq => simpa using add_mem hp hq
  | monomial n q =>
    have hx : algebraMap BinaryPolynomial_1 E (C X) ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)} :=
      Algebra.subset_adjoin (Set.mem_singleton _)
    rw [← C_mul_X_pow_eq_monomial, C_mul, C_pow, map_mul, map_pow]
    refine mul_mem ?_ (pow_mem hx n)
    have hq : algebraMap ℚ E q ∈ ℚ⟮ι f⟯ := IntermediateField.algebraMap_mem _ q
    have := Subalgebra.algebraMap_mem (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) (⟨_, hq⟩ : ℚ⟮ι f⟯)
    rw [IntermediateField.algebraMap_apply] at this
    rw [map_double_const]
    exact this

end Setup

section Main
variable {f : BinaryPolynomial_1}

theorem eval_binary_polynomial_1 (a : BinaryPolynomial_1) : a.eval₂ ((algebraMap BinaryPolynomial_1 E).comp C) (ι X) = ι a := by
  rw [ι, ι, ← hom_eval₂, eval₂_C_X]

theorem map_sub_constant_monic_degree {B : Type*} [CommRing B] [Nontrivial B] (hf : f.Monic) (hd : 1 ≤ f.natDegree)
    (ψ : ℚ[X] →+* B) (τ : B) :
    (f.map ψ - C τ).Monic ∧ (f.map ψ - C τ).natDegree = f.natDegree := by
  refine ⟨(hf.map ψ).sub_of_left ?_, by rw [natDegree_sub_C, hf.natDegree_map]⟩
  refine degree_C_le.trans_lt ?_
  rw [degree_eq_natDegree (hf.map ψ).ne_zero, hf.natDegree_map]
  exact_mod_cast hd

theorem is_integral_indeterminate_of_monic (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) (ι X) := by
  let A := Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}
  let ψ : ℚ[X] →+* A := ((algebraMap BinaryPolynomial_1 E).comp C).codRestrict A (fun h => map_const_mem_adjoin f h)
  have ht : ι f ∈ A := Subalgebra.algebraMap_mem A (⟨ι f, mem_adjoin_simple_self ℚ (ι f)⟩ : ℚ⟮ι f⟯)
  refine ⟨f.map ψ - C ⟨ι f, ht⟩, (map_sub_constant_monic_degree hf hd ψ _).1, ?_⟩
  rw [eval₂_sub, eval₂_C, eval₂_map]
  have e : (algebraMap A E).comp ψ = (algebraMap BinaryPolynomial_1 E).comp C := RingHom.ext fun _ => rfl
  rw [e, eval_binary_polynomial_1, sub_eq_zero]
  rfl

theorem coordinate_transcendental (hd : 1 ≤ f.natDegree) : Transcendental (ℚ⟮ι f⟯) (ι (C X)) := by
  classical
  rintro ⟨G, hne_106, hG⟩
  have hden : ∀ n ∈ Finset.range (G.natDegree + 1),
      relative_integrality_1 (intermediate_subring_1 f) (intermediate_subring_1 f) (G.coeff n : E) :=
    fun n _ => relative_integrality_of_mem_adjoin f (G.coeff n).2
  obtain ⟨b, hb, analytic_polynomial_condition_of_special_linear, hbG⟩ := relative_integrality_1.adjoin_descent le_rfl _ _ hden
  choose! r hr using fun n hn => RingHom.mem_range.1 (hbG n hn)
  let B : BinaryPolynomial_1 := ∑ n ∈ Finset.range (G.natDegree + 1), (r n).map C * C (X ^ n)
  have hB : algebraMap BinaryPolynomial_1 E (B.comp f) = 0 := by
    have e1 : b * aeval (ι (C X)) G = 0 := by rw [hG, mul_zero]
    rw [aeval_eq_sum_range, Finset.mul_sum] at e1
    rw [← e1, ← coe_compRingHom_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [coe_compRingHom_apply, mul_comp, C_comp, map_mul, Algebra.smul_def, ← mul_assoc]
    congr 1
    · exact hr n hn
    · rw [C_pow, map_pow]
      rfl
  have hB0 : B = 0 := eq_zero_of_comp_eq_zero_1 hd ((map_eq_zero_iff _ (IsFractionRing.injective BinaryPolynomial_1 E)).1 hB)
  apply hne_106
  refine Polynomial.ext fun n => ?_
  rw [coeff_zero]
  by_cases hn : n ∈ Finset.range (G.natDegree + 1)
  · have hr0 : r n = 0 := by
      ext m
      have := congrArg (fun p : BinaryPolynomial_1 => (p.coeff m).coeff n) hB0
      simp only [B, finsetSum_coeff, coeff_mul_C, coeff_map, coeff_zero] at this
      simpa [coeff_C_mul, coeff_X_pow, hn] using this
    have := hr n hn
    rw [hr0, map_zero, eq_comm, mul_eq_zero] at this
    exact_mod_cast this.resolve_left analytic_polynomial_condition_of_special_linear
  · exact coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using hn)

end Main

section DifferentialMatrixModel
variable {f : BinaryPolynomial_1}

abbrev binary_form_field (f : BinaryPolynomial_1) : IntermediateField (ℚ⟮ι f⟯) E :=
  IntermediateField.adjoin (ℚ⟮ι f⟯) {ι (C X)}

def binary_form_algebra_map (f : BinaryPolynomial_1) : ℚ[X] →+* binary_form_field f := ((algebraMap BinaryPolynomial_1 E).comp C).codRestrict (binary_form_field f)
  (fun h => IntermediateField.algebra_adjoin_le_adjoin _ _ (map_const_mem_adjoin f h))

theorem mem_binary_form_field : ι f ∈ binary_form_field f :=
  (binary_form_field f).algebraMap_mem ⟨ι f, mem_adjoin_simple_self ℚ (ι f)⟩

def specialize_to_univariate (f : BinaryPolynomial_1) : (binary_form_field f)[X] := f.map (binary_form_algebra_map f) - C ⟨ι f, mem_binary_form_field⟩

theorem aeval_specialization_eq_zero : aeval (ι X) (specialize_to_univariate f) = 0 := by
  rw [specialize_to_univariate, map_sub, aeval_C, aeval_def, eval₂_map]
  have e : (algebraMap (binary_form_field f) E).comp (binary_form_algebra_map f) = (algebraMap BinaryPolynomial_1 E).comp C :=
    RingHom.ext fun _ => rfl
  rw [e, eval_binary_polynomial_1, sub_eq_zero]
  rfl

theorem variable_integral_over_binary_field (hf : f.Monic) (hd : 1 ≤ f.natDegree) : IsIntegral (binary_form_field f) (ι X) :=
  ⟨specialize_to_univariate f, (map_sub_constant_monic_degree hf hd _ _).1, aeval_specialization_eq_zero⟩

theorem monic_relation_over_simple_extension (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    minpoly (binary_form_field f) (ι X) = specialize_to_univariate f := by
  classical
  obtain ⟨hm, exists_weighted_homogeneous_monic_relation⟩ := map_sub_constant_monic_degree hf hd (binary_form_algebra_map f) ⟨ι f, mem_binary_form_field⟩
  have hint := variable_integral_over_binary_field hf hd
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hm
    (minpoly.dvd _ _ aeval_specialization_eq_zero) ?_).symm
  rw [exists_weighted_homogeneous_monic_relation]
  by_contra hlt
  push Not at hlt
  set m := minpoly (binary_form_field f) (ι X) with h_loc_5267
  have hden : ∀ j ∈ Finset.range f.natDegree,
      relative_integrality_1 (intermediate_subring f) (intermediate_subring f) (m.coeff j : E) :=
    fun j _ => relative_integrality_of_adjoin_1 f (m.coeff j).2
  obtain ⟨b, hb, analytic_polynomial_condition_of_special_linear, dedekind_bound_of_eliminant⟩ := relative_integrality_1.adjoin_descent le_rfl _ _ hden
  choose! a ha using fun j hj => RingHom.mem_range.1 (dedekind_bound_of_eliminant j hj)
  have hsum : ∑ j : Fin f.natDegree, (a j).comp f * X ^ (j : ℕ) = 0 := by
    apply IsFractionRing.injective BinaryPolynomial_1 E
    rw [map_zero, map_sum]
    have e1 : b * aeval (ι X) m = 0 := by rw [h_loc_5267, minpoly.aeval, mul_zero]
    rw [aeval_eq_sum_range' hlt, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range] at e1
    rw [← e1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, Algebra.smul_def, ← mul_assoc]
    congr 1
    exact ha j (Finset.mem_range.2 j.isLt)
  have h0 := comp_power_sum_eq_zero hf hd (fun j => a j) hsum ⟨m.natDegree, hlt⟩
  have := ha m.natDegree (Finset.mem_range.2 hlt)
  simp only [h0, map_zero] at this
  rw [coeff_natDegree, (minpoly.monic hint).leadingCoeff] at this
  simp only [OneMemClass.coe_one, mul_one] at this
  exact analytic_polynomial_condition_of_special_linear this.symm

theorem adjoin_indeterminate_eq_top (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    Algebra.adjoin (binary_form_field f) {ι X} = ⊤ := by
  have hmem : ∀ a : BinaryPolynomial_1, algebraMap BinaryPolynomial_1 E a ∈ IntermediateField.adjoin (binary_form_field f) {ι X} := by
    intro a
    apply IntermediateField.algebra_adjoin_le_adjoin
    have e : aeval (ι X) (a.map (binary_form_algebra_map f)) = algebraMap BinaryPolynomial_1 E a := by
      rw [aeval_def, eval₂_map]
      exact eval_binary_polynomial_1 a
    rw [← e]
    exact aeval_mem_adjoin_singleton _ _
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (variable_integral_over_binary_field hf hd).isAlgebraic, eq_top_iff]
  intro z _
  rw [IntermediateField.mem_toSubalgebra]
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := BinaryPolynomial_1) z
  exact div_mem (hmem a) (hmem b)

def binary_form_power_basis (hf : f.Monic) (hd : 1 ≤ f.natDegree) : PowerBasis (binary_form_field f) E :=
  (Algebra.adjoin.powerBasis (variable_integral_over_binary_field hf hd)).map
    ((Subalgebra.equivOfEq _ _ (adjoin_indeterminate_eq_top hf hd)).trans Subalgebra.topEquiv)

theorem adjoin_gen_eq_X (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    (binary_form_power_basis hf hd).gen = ι X := by
  simp [binary_form_power_basis]

theorem linear_independent_smul_generator (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    Module.finrank (binary_form_field f) E = f.natDegree := by
  rw [(binary_form_power_basis hf hd).finrank, ← (binary_form_power_basis hf hd).natDegree_minpoly,
    adjoin_gen_eq_X, monic_relation_over_simple_extension hf hd]
  exact (map_sub_constant_monic_degree hf hd _ _).2

end DifferentialMatrixModel

end prime_absolute_value_condition_15
end w_arith.Deduction_1.RationalValues_1
