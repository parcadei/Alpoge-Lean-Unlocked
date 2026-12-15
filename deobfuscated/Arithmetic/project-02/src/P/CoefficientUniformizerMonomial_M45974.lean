import P.PrincipalPartBasis_M51597
import P.MatrixSmulSumComp_M78578
import P.LocalSpecialDimensionAdd_M38311
import P.IntegralMatrixBound_M31025

namespace w_arith.IntermediateFieldIndependence_2.Variants_1

open Module uniform_ideal_estimate
open scoped Classical

set_option linter.unusedVariables false

section
variable {k F : Type} [Field k] [Field F] [Algebra k F] (X : Frame k F) {r : ℕ}

def GeneratedDegreeBound (n : ℤ) (P : Place_1 k F) (z : F) (e : ℕ → F) : Prop := ∀ j : ℕ, e j ∈ X.R n (Finsupp.single P ((j : ℤ) + 1)) ∧
  ((n = 1 ∧ j = 0 ∧ e j = 0) ∨ ∀ i, eval_two_relation_of_algebraic_coefficients X n z P (polynomial_family_relation_of_det_bound i) (e j) = if i = j then 1 else 0)

def divisor_derivation_matrix_condition (n : ℤ) (a : Derivation ℤ F F) (D : Finset (Place_1 k F)) (z : Place_1 k F → F) (N : ℕ) (q : Fin r → F)
    (τ : k) : Prop := ∃ e, (∀ P ∈ D, GeneratedDegreeBound X n P (z P) (e P)) ∧ local_approximation_condition_2 X n a D z N e q τ

variable [IsCurveFunctionField k F]

theorem coefficient_uniformizer_monomial (cl : Bou_101) (co : local_expansion_and_residue_laws) (X : Frame k F) {P : Place_1 k F} {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1)
    (n i l : ℤ) : eval_two_relation_of_algebraic_coefficients X n z P i (z ^ l * X.D z ^ n) = if i = l then 1 else 0 := by
  rw [eval_two_relation_of_algebraic_coefficients, mul_div_assoc, div_self (zpow_ne_zero n (X.deriv_ne_zero_of_order_one_1 cl.field_algebra_condition cl.continuous_polynomial_eq cl.field_algebra_condition_10 P hz)),
    (co k F X P z hz).2.2.1, ← (algebraMap k F).map_one, (co k F X P z hz).2.2.2.1]
  simp only [sub_eq_zero]

theorem exists_generated_degree_bound (cl : Bou_101) (co : local_expansion_and_residue_laws) {P : Place_1 k F} {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) : ∃ e, GeneratedDegreeBound X 1 P z e := by
  have : ∀ j : ℕ, ∃ f, f ∈ X.R 1 (Finsupp.single P (((j + 1 : ℕ) : ℤ) + 1)) ∧
      ∀ i, eval_two_relation_of_algebraic_coefficients X 1 z P (polynomial_family_relation_of_det_bound i) f = if i = j + 1 then 1 else 0 := fun j => by
    obtain ⟨f, f1, f2⟩ := (cl.dual_intermediate_field_bound k F X X.K {P} fun _ => z ^ polynomial_family_relation_of_det_bound (j + 1) * X.D z ^ (1 : ℤ)).2 fun q hq => by
      obtain ⟨c, rfl⟩ := cl.field_algebra_condition_20 k F q fun Q => by simpa using (mem_place_ring_iff cl).1 hq Q
      have := coefficient_uniformizer_monomial cl co X hz 1 (-1) (polynomial_family_relation_of_det_bound (j + 1))
      rw [if_neg (by rw [polynomial_family_relation_of_det_bound]; omega), eval_two_relation_of_algebraic_coefficients, zpow_one] at this
      rw [Finset.sum_singleton, mul_comm, (cl.field_algebra_condition_23 k F X P _ 0 c).2, (co k F X P z hz).2.2.2.2.2.2.2.2.2,
        zpow_one, this, mul_zero]
    have h : ∀ l < 0, eval_two_relation_of_algebraic_coefficients X 1 z P l f = if l = polynomial_family_relation_of_det_bound (j + 1) then 1 else 0 := fun l hl => by
      have := (local_order_iff_coeff_vanish X co hz 1 0 _).1 (by simpa only [zero_sub, one_mul] using f1 P (by simp)) l hl
      rwa [← galois_dimension_eq X co hz, map_sub, sub_eq_zero, galois_dimension_eq, galois_dimension_eq, coefficient_uniformizer_monomial cl co X hz] at this
    refine ⟨f, (mem_place_ring_iff cl).2 fun Q => ?_, fun i => ?_⟩
    · by_cases c : Q = P
      · subst c
        refine (local_order_iff_coeff_vanish X co hz 1 _ _).2 fun l hl => ?_
        rw [Finsupp.single_eq_same] at hl
        rw [h l (by omega), if_neg (by rw [polynomial_family_relation_of_det_bound]; omega)]
      · simpa [Finsupp.single_eq_of_ne c] using f2 Q (by simpa using c)
    · rw [h _ (by rw [polynomial_family_relation_of_det_bound]; omega)]
      simp only [polynomial_family_relation_of_det_bound, neg_inj, add_left_inj, Nat.cast_inj]
  choose e e1 e2 using this
  refine ⟨fun j => j.casesOn 0 e, ?_⟩
  rintro (_ | j)
  exacts [⟨zero_mem _, Or.inl ⟨rfl, rfl, rfl⟩⟩, ⟨e1 j, Or.inr (e2 j)⟩]

theorem special_dimension_at_place (cl : Bou_101) (co : local_expansion_and_residue_laws) {n : ℤ} {z : Place_1 k F → F} (hz : ∀ P : Place_1 k F, P.valuation_pow_degree_le_of_total_degree_le (z P) = 1)
    {P : Place_1 k F} {e : ℕ → F} (he : GeneratedDegreeBound X n P (z P) e) (j : ℕ) (Q : Place_1 k F) (i : ℕ) :
    eval_two_relation_of_algebraic_coefficients X n (z Q) Q (polynomial_family_relation_of_det_bound i) (e (j + 1)) = if P = Q ∧ j + 1 = i then 1 else 0 := by
  by_cases c : Q = P
  · simp [c, (he (j + 1)).2.resolve_left (by simp), eq_comm]
  · rw [if_neg fun h => c h.1.symm]
    exact (local_order_iff_coeff_vanish X co (hz Q) n 0 _).1 (by simpa [Finsupp.single_eq_of_ne c] using (mem_place_ring_iff cl).1 (he (j + 1)).1 Q) _
      (by rw [polynomial_family_relation_of_det_bound]; omega)

theorem matrix_of_compatible_reduction_lift (cl : Bou_101) (co : local_expansion_and_residue_laws) (la : matrix_integrality_condition_2) (lo : integral_matrix_condition_1) {d : Derivation ℤ k k}
    {a : Derivation ℤ F F} {D : Finset (Place_1 k F)} {z : Place_1 k F → F} {N : ℕ} {e : Place_1 k F → ℕ → F}
    {q : Fin r → F} (ha : CompatibleReductionLift d a) (hp : derivation_place_condition a D z N) (he : ∀ P ∈ D, GeneratedDegreeBound X 1 P (z P) (e P))
    (hq : Submodule.span k (Set.range q) = X.R 1 0) : ∃ τ, local_approximation_condition_2 X 1 a D z N e q τ := by
  have : ∀ i, ∃ m : Fin r → k, ∑ j, m j • q j = exists_simple_lie_retract X 1 a (q i) -
      ∑ x ∈ D, ∑ j ∈ Finset.range N, eval_two_relation_of_algebraic_coefficients X 1 (z x) x (polynomial_family_relation_of_det_bound j) (exists_simple_lie_retract X 1 a (q i)) • e x j := fun i => by
    have exists_positive_trace_ratio : ∀ P : Place_1 k F, P.finrank_le_sum_local_contributions (0 - 1 * X.K P) (q i) := fun P => by
      simpa using (mem_place_ring_iff cl).1 (hq.le (Submodule.subset_span ⟨i, rfl⟩)) P
    have off : ∀ (P : Place_1 k F) (c : Place_1 k F → ℕ → k), P.finrank_le_sum_local_contributions (0 - 1 * X.K P)
        (∑ x ∈ D.erase P, ∑ j ∈ Finset.range N, c x j • e x j) := fun P c =>
      P.local_bound_sum cl.to_add_valuation_1 _ _ _ fun x hx => P.local_bound_sum cl.to_add_valuation_1 _ _ _ fun j _ => local_bound_const_mul_1 cl _ (by
        simpa [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hx).symm] using
          (mem_place_ring_iff cl).1 (he x (Finset.mem_of_mem_erase hx) j).1 P)
    refine (Submodule.mem_span_range_iff_exists_fun k).1 (hq.ge ((mem_place_ring_iff cl).2 fun P => ?_))
    by_cases c : P ∈ D
    · have map_zeta_ratio_inv_action := (hp.1 P c).1
      have d0 := X.deriv_ne_zero_of_order_one_1 cl.field_algebra_condition cl.continuous_polynomial_eq cl.field_algebra_condition_10 P map_zeta_ratio_inv_action
      have tendsto_inv_pow_at_top_zero : eval_two_relation_of_algebraic_coefficients X 1 (z P) P (polynomial_family_relation_of_det_bound 0) (exists_simple_lie_retract X 1 a (q i)) = 0 := by
        obtain ⟨a1, -, -, -, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, -, -, hierarchy_le_of_domain_vector, -⟩ := co k F X P _ map_zeta_ratio_inv_action
        have h1 := (((lo k F X d _ (compatible_lift_add_test (X := X) ha (-(a (z P) / X.D (z P))))).2 P _ map_zeta_ratio_inv_action).2.1
          (Or.inl (by simp [d0])) _).1 ((hierarchy_le_of_domain_vector 1 0 _).1 (exists_positive_trace_ratio P))
        rw [eval_two_relation_of_algebraic_coefficients, ((la k F X).2.2.2 d a ha).2 1 _ _ d0]
        generalize q i / X.D (z P) ^ (1 : ℤ) = h at h1
        rw [show a h + ((1 : ℤ) : F) * (X.D (a (z P)) / X.D (z P)) * h =
          (a + exists_finite_valuation_test X (-(a (z P) / X.D (z P)))) h + X.D (a (z P) * h) / X.D (z P) by simp; ring, a1, iterate_ack_le_higher_ack,
          (iterate_two_pow_le_ack _ _).1 h1 _ (by decide)]
        simp [polynomial_family_relation_of_det_bound]
      rw [← Finset.add_sum_erase _ _ c, ← sub_sub]
      refine P.local_bound_sub cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1 ((local_order_iff_coeff_vanish X co map_zeta_ratio_inv_action 1 0 _).2 fun l hl => ?_) (off P _)
      obtain ⟨i', rfl⟩ : ∃ i', l = polynomial_family_relation_of_det_bound i' := ⟨(-l - 1).toNat, by rw [polynomial_family_relation_of_det_bound]; omega⟩
      rw [← galois_dimension_eq X co map_zeta_ratio_inv_action, map_sub, map_sum, Finset.sum_congr rfl
        (g := fun j => if i' = j then eval_two_relation_of_algebraic_coefficients X 1 (z P) P (polynomial_family_relation_of_det_bound j) (exists_simple_lie_retract X 1 a (q i)) else 0) fun j _ => by
          rcases (he P c j).2 with ⟨-, rfl, -⟩ | h
          exacts [by simp [tendsto_inv_pow_at_top_zero], by simp [galois_dimension_eq, h]], Finset.sum_ite_eq, galois_dimension_eq]
      split_ifs with h
      · exact sub_self _
      · rw [sub_zero]
        refine (local_order_iff_coeff_vanish X co map_zeta_ratio_inv_action 1 (-N) _).1 (P.place_order_antitone (by omega)
          ((((lo k F X d a ha).2 P _ map_zeta_ratio_inv_action).1 N (hp.1 P c).2 _ _ (exists_positive_trace_ratio P)).2 1)) _ ?_
        rw [Finset.mem_range] at h
        rw [polynomial_family_relation_of_det_bound]
        omega
    · refine P.local_bound_sub cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1 ?_ (Finset.erase_eq_of_notMem c ▸ off P _)
      simpa using (((lo k F X d a ha).2 P _ (P.rec_101 cl.algebraic_extension_condition_3)).2.1 (hp.2 P c) _).2 1 (by simpa using exists_positive_trace_ratio P)
  choose m hm using this
  exact ⟨_, Matrix.of m, fun i => eq_add_of_sub_eq (hm i).symm, rfl⟩

end

def integral_matrix_hypothesis : Prop := tower_pairing_criterion fun k F _ _ _ _ X => ∀ f (D : Finset (Place_1 k F)) z N, D.Nonempty →
  derivation_place_condition (exists_finite_valuation_test X f) D z N → ∃ σ : k, ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F) τ, independent_mod_submodule k q (X.R n 0) →
    divisor_derivation_matrix_condition X n (exists_finite_valuation_test X f) D z N q τ → τ = (integer_index_transform n : k) * σ

def matrix_submodule_condition_9 : Prop := tower_pairing_criterion fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D D' : Finset (Place_1 k F)) z z'
  (N N' : ℕ), CompatibleReductionLift d a → derivation_place_condition a D z N → D ⊆ D' → N < N' → (∀ P ∈ D, z' P = z P) → (∀ P ∈ D', P.valuation_pow_degree_le_of_total_degree_le (z' P) = 1) →
    derivation_place_condition a D' z' N' ∧ ∀ n (e e' : Place_1 k F → ℕ → F) (r : ℕ) (q : Fin r → F) τ, (∀ P ∈ D, e' P = e P) →
      (∀ P ∈ D', GeneratedDegreeBound X n P (z' P) (e' P)) → (∀ i, q i ∈ X.R n 0) → local_approximation_condition_2 X n a D z N e q τ →
        local_approximation_condition_2 X n a D' z' N' e' q τ

def local_comparison_condition : Prop := tower_pairing_criterion fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) (u : k) a a'
  (D D' : Finset (Place_1 k F)) z z' N N', CompatibleReductionLift d a → CompatibleReductionLift (u • d) a' → derivation_place_condition a D z N → derivation_place_condition a' D' z' N' →
    Disjoint D D' → D'.Nonempty → ∃ σ : k, ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F) τ τ', independent_mod_submodule k q (X.R n 0) →
      divisor_derivation_matrix_condition X n a D z N q τ → divisor_derivation_matrix_condition X n a' D' z' N' q τ' → τ' = u * τ + (integer_index_transform n : k) * σ

def global_comparison_condition_1 : Prop := tower_pairing_criterion fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D : Finset (Place_1 k F)) z N n
  (r : ℕ) (q : Fin r → F) (g : Matrix (Fin r) (Fin r) k) τ, CompatibleReductionLift d a → (∀ P ∈ D, P.valuation_pow_degree_le_of_total_degree_le (z P) = 1) →
    (∀ i, q i ∈ X.R n 0) → g.det ≠ 0 → divisor_derivation_matrix_condition X n a D z N q τ →
      divisor_derivation_matrix_condition X n a D z N (fun i => ∑ j, g i j • q j) (τ + d g.det / g.det)

open DerivationMatrix in
theorem matrix_bound_of_finite_rank : Bou_101 → local_expansion_and_residue_laws → pos_def_congruence_reduction → global_comparison_condition_1 := by
  intro _ hC blo_104 k F _ _ _ _ X d a D z N n r q g τ hl hz hq hg hH
  obtain ⟨e, he, m, height_bihomogeneous_le, hτ⟩ := hH
  have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
  refine ⟨e, he, (g * m + g.map d) * g⁻¹, fun i => ?_, ?_⟩
  · beta_reduce at height_bihomogeneous_le ⊢
    have hc : ∀ x ∈ D, ∀ j : ℕ, eval_two_relation_of_algebraic_coefficients X n (z x) x (polynomial_family_relation_of_det_bound j) (exists_simple_lie_retract X n a (∑ l, g i l • q l)) =
        ∑ l, g i l * eval_two_relation_of_algebraic_coefficients X n (z x) x (polynomial_family_relation_of_det_bound j) (exists_simple_lie_retract X n a (q l)) := by
      intro x hx j
      obtain ⟨L, hL⟩ := exists_linear_coeff_functional hC X x (hz x hx) n (polynomial_family_relation_of_det_bound j)
      have h0 : ∀ l, L (q l) = 0 := fun l => (hL _).symm.trans (frame_coefficient_vanishes_at_uniformizer hC X x (hz x hx) n j (hq l))
      simp only [hL, derivation_sum_smul X n hl, map_sum, map_add, map_smul, h0, smul_eq_mul, mul_zero, add_zero]
    have hp : ∑ x ∈ D, ∑ j ∈ Finset.range N, eval_two_relation_of_algebraic_coefficients X n (z x) x (polynomial_family_relation_of_det_bound j) (exists_simple_lie_retract X n a (∑ l, g i l • q l)) • e x j =
        ∑ l, g i l • ∑ x ∈ D, ∑ j ∈ Finset.range N, eval_two_relation_of_algebraic_coefficients X n (z x) x (polynomial_family_relation_of_det_bound j) (exists_simple_lie_retract X n a (q l)) • e x j := by
      rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun j _ => by rw [hc x hx j, Finset.sum_smul]]
      simp only [Finset.smul_sum, smul_smul]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
    have hr : ∑ l, g i l • exists_simple_lie_retract X n a (q l) = ∑ l, g i l • (∑ j, m l j • q j +
        ∑ x ∈ D, ∑ j ∈ Finset.range N, eval_two_relation_of_algebraic_coefficients X n (z x) x (polynomial_family_relation_of_det_bound j) (exists_simple_lie_retract X n a (q l)) • e x j) :=
      Finset.sum_congr rfl fun l _ => congrArg _ (height_bihomogeneous_le l)
    rw [hp, matrix_smul_sum_comp, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, derivation_sum_smul X n hl]
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, Matrix.map_apply]
    rw [← matrix_smul_sum_comp g m, hr]
    simp only [smul_add, Finset.sum_add_distrib]
    abel
  · rw [hτ, Matrix.add_mul, Matrix.trace_add, blo_104 k d r g hg, Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    ring

open FiniteSupport_2 in
theorem finite_bound_of_integral_matrix : Bou_101 → local_expansion_and_residue_laws → integral_matrix_condition_1 → matrix_submodule_condition_9 := by
  intro hL hC hO k F _ _ _ _ X d a D D' z z' N N' hlift mem_adjoint_orbit_approximation_1 hsub hN hz hz'
  have hnew : ∀ P ∈ D', P ∉ D → P.finrank_le_sum_local_contributions 0 (a (z' P)) := by
    intro P hP h_loc_22298
    have hp := P.rec_101 hL.algebraic_extension_condition_3
    refine (((hO k F X d a hlift).2 P P.exists_bounded_homogeneous_reduction hp).2.1 (mem_adjoint_orbit_approximation_1.2 P h_loc_22298) (z' P)).1 (Or.inr ?_)
    rw [hz' P hP]
    norm_num
  refine ⟨⟨fun P hP => ⟨hz' P hP, ?_⟩, fun P hP => mem_adjoint_orbit_approximation_1.2 P fun h => hP (hsub h)⟩, ?_⟩
  · by_cases h_loc_22298 : P ∈ D
    · rw [hz P h_loc_22298]
      exact P.place_order_antitone (by omega) (mem_adjoint_orbit_approximation_1.1 P h_loc_22298).2
    · exact P.place_order_antitone (by omega) (hnew P hP h_loc_22298)
  intro n e e' r q τ he hpe hq hτ
  have hV : ∀ P ∈ D', ∀ f, P.finrank_le_sum_local_contributions (-(n * X.K P)) f → ∀ l < -((if P ∈ D then N else 0 : ℕ) : ℤ),
      eval_two_relation_of_algebraic_coefficients X n (z' P) P l (exists_simple_lie_retract X n a f) = 0 := by
    intro P hP f hf l hl
    obtain ⟨-, -, -, -, has_independent_restrictions, -, -, -, height_ratio_le, -⟩ := hC k F X P (z' P) (hz' P hP)
    obtain ⟨h1, h2, -, -⟩ := (hO k F X d a hlift).2 P (z' P) (hz' P hP)
    by_cases h_loc_22298 : P ∈ D
    · simp only [h_loc_22298, ↓reduceIte] at hl
      exact local_derivative_order_bound X has_independent_restrictions height_ratio_le ((h1 N (by rw [hz P h_loc_22298]; exact (mem_adjoint_orbit_approximation_1.1 P h_loc_22298).2) _ f hf).2 n) hl
    · simp only [h_loc_22298, ↓reduceIte, Nat.cast_zero] at hl
      exact local_derivative_order_bound X has_independent_restrictions height_ratio_le (M := 0) (by rw [sub_zero]; exact (h2 (hnew P hP h_loc_22298) f).2 n hf) hl
  have hW : ∀ P ∈ D', ∀ j : ℕ, (if P ∈ D then N else 0) ≤ j →
      eval_two_relation_of_algebraic_coefficients X n (z' P) P (polynomial_family_relation_of_det_bound j) (exists_simple_lie_retract X n a (e' P j)) - P.exists_nonzero_coeff_expansion (z' P) 1 (a (z' P)) * ((polynomial_family_relation_of_det_bound j + n : ℤ) : k) = 0 := by
    intro P hP j hj
    obtain ⟨log_height_add_le_of_finrank_le, -, hshift, hconst, has_independent_restrictions, -, -, -, height_ratio_le, -⟩ := hC k F X P (z' P) (hz' P hP)
    have hDz := X.deriv_ne_zero_of_order_one_1 hL.field_algebra_condition hL.continuous_polynomial_eq hL.field_algebra_condition_10 P (hz' P hP)
    rcases (hpe P hP j).2 with ⟨rfl, rfl, h0⟩ | h0
    · simp [h0, exists_simple_lie_retract, polynomial_family_relation_of_det_bound, ← galois_dimension_eq X hC (hz' P hP)]
    have hreg := coefficient_expansion_of_constants X (n := n) log_height_add_le_of_finrank_le hshift hconst has_independent_restrictions height_ratio_le hDz
      (e := fun l => if l = j then e' P j else z' P ^ polynomial_family_relation_of_det_bound l * X.D (z' P) ^ n) (fun i l => by
        by_cases c : l = j
        · simp [c, h0]
        · simp only [if_neg c, coefficient_uniformizer_monomial hL hC X (hz' P hP), polynomial_family_relation_of_det_bound, neg_inj, add_left_inj, Nat.cast_inj]) j
    simp only [if_true] at hreg
    have hsplit : e' P j = (e' P j - z' P ^ polynomial_family_relation_of_det_bound j * X.D (z' P) ^ n) + z' P ^ polynomial_family_relation_of_det_bound j * X.D (z' P) ^ n := by ring
    rw [hsplit, FiniteSupport_2.lie_retract_add, local_special_dimension_add X log_height_add_le_of_finrank_le, hV P hP _ hreg _ ?_,
      ((hO k F X d a hlift).2 P (z' P) (hz' P hP)).2.2.2 n (polynomial_family_relation_of_det_bound j) (polynomial_family_relation_of_det_bound j)]
    · simp
    · unfold polynomial_family_relation_of_det_bound
      split_ifs at hj ⊢ <;> omega
  have hqr : ∀ (i : Fin r) (P : Place_1 k F), P.finrank_le_sum_local_contributions (-(n * X.K P)) (q i) := fun i P => by
    have h := (hL.algebraic_extension_condition_1 k F (n • X.K + 0) (q i)).1 (hq i) P
    simpa [Finsupp.smul_apply] using h
  have hrange : Finset.range N ⊆ Finset.range N' := fun j hj =>
    Finset.mem_range.2 ((Finset.mem_range.1 hj).trans_le hN.le)
  obtain ⟨m, hm1, par_101⟩ := hτ
  unfold local_approximation_condition_2 finite_expansion_condition
  beta_reduce at hm1 par_101 ⊢
  refine ⟨m, fun i => (hm1 i).trans ?_, par_101.trans ?_⟩
  · congr 1
    calc ∑ x ∈ D, ∑ j ∈ Finset.range N, eval_two_relation_of_algebraic_coefficients X n (z x) x (polynomial_family_relation_of_det_bound j) (exists_simple_lie_retract X n a (q i)) • e x j
        = ∑ x ∈ D, ∑ j ∈ Finset.range N, eval_two_relation_of_algebraic_coefficients X n (z' x) x (polynomial_family_relation_of_det_bound j) (exists_simple_lie_retract X n a (q i)) • e' x j :=
          Finset.sum_congr rfl fun x hx => by rw [hz x hx, he x hx]
      _ = ∑ x ∈ D, ∑ j ∈ Finset.range N', eval_two_relation_of_algebraic_coefficients X n (z' x) x (polynomial_family_relation_of_det_bound j) (exists_simple_lie_retract X n a (q i)) • e' x j :=
          Finset.sum_congr rfl fun x hx => Finset.sum_subset hrange  fun j _ h_le_4657 => by
            rw [hV x (hsub hx) _ (hqr i x) _ (by simp only [hx, ↓reduceIte]; simp at h_le_4657; unfold polynomial_family_relation_of_det_bound; omega),
              zero_smul]
      _ = _ := Finset.sum_subset hsub fun x hx hxD => Finset.sum_eq_zero fun j _ => by
            rw [hV x hx _ (hqr i x) _ (by simp only [hxD, ↓reduceIte, Nat.cast_zero]; unfold polynomial_family_relation_of_det_bound; omega), zero_smul]
  · congr 1
    calc ∑ x ∈ D, ∑ j ∈ Finset.range N, (eval_two_relation_of_algebraic_coefficients X n (z x) x (polynomial_family_relation_of_det_bound j) (exists_simple_lie_retract X n a (e x j)) -
          x.exists_nonzero_coeff_expansion (z x) 1 (a (z x)) * ((polynomial_family_relation_of_det_bound j + n : ℤ) : k))
        = ∑ x ∈ D, ∑ j ∈ Finset.range N, (eval_two_relation_of_algebraic_coefficients X n (z' x) x (polynomial_family_relation_of_det_bound j) (exists_simple_lie_retract X n a (e' x j)) -
          x.exists_nonzero_coeff_expansion (z' x) 1 (a (z' x)) * ((polynomial_family_relation_of_det_bound j + n : ℤ) : k)) :=
          Finset.sum_congr rfl fun x hx => by rw [hz x hx, he x hx]
      _ = ∑ x ∈ D, ∑ j ∈ Finset.range N', (eval_two_relation_of_algebraic_coefficients X n (z' x) x (polynomial_family_relation_of_det_bound j) (exists_simple_lie_retract X n a (e' x j)) -
          x.exists_nonzero_coeff_expansion (z' x) 1 (a (z' x)) * ((polynomial_family_relation_of_det_bound j + n : ℤ) : k)) :=
          Finset.sum_congr rfl fun x hx => Finset.sum_subset hrange  fun j _ h_le_4657 =>
            hW x (hsub hx) j (by simp only [hx, ↓reduceIte]; simpa using h_le_4657)
      _ = _ := Finset.sum_subset hsub fun x hx hxD => Finset.sum_eq_zero fun j _ =>
            hW x hx j (by simp only [hxD, ↓reduceIte]; omega)

theorem finite_matrix_bound_of_two_estimates : Bou_101 → local_expansion_and_residue_laws → matrix_integrality_condition_2 → matrix_submodule_condition_9 → integral_matrix_hypothesis → local_comparison_condition := by
  intro cl co la en commuting_span_involution_bound k F _ _ _ _ X d u a a' D D' z z' N N' ha ha' hp hp' hd eva_108
  have nm : ∀ P ∈ D', P ∉ D := fun P h => Finset.disjoint_right.1 hd h
  have hz : ∀ P ∈ D ∪ D', P.valuation_pow_degree_le_of_total_degree_le (if P ∈ D then z P else z' P) = 1 := fun P hP => by
    split_ifs with h
    exacts [(hp.1 P h).1, (hp'.1 P (by simpa [h] using hP)).1]
  obtain ⟨p1, e1⟩ := en k F X d a D (D ∪ D') z _ N (N + N' + 1) ha hp Finset.subset_union_left (by omega)
    (fun P h => if_pos h) hz
  obtain ⟨p2, e2⟩ := en k F X _ a' D' (D ∪ D') z' _ N' (N + N' + 1) ha' hp' Finset.subset_union_right (by omega)
    (fun P h => if_neg (nm P h)) hz
  obtain ⟨f, hf⟩ : ∃ f, exists_finite_valuation_test X f = a' + algebraMap k F (-u) • a := ⟨_, by
    rw [map_neg, neg_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq']
    exact (((la k F X).2.2.2 _ _ (derivation_smul_constant ha u)).1 a' ha').symm⟩
  obtain ⟨σ, hσ⟩ := commuting_span_involution_bound k F X f _ _ _ (eva_108.mono Finset.subset_union_right) (hf ▸ p2.add cl (p1.smul cl _))
  refine ⟨σ, fun n hn r q τ τ' hq ⟨e, he, h⟩ ⟨e', lie_bracket_eq_zero_of_ne, h'⟩ => ?_⟩
  have chart_linear_comp_eq_transition : ∀ P ∈ D ∪ D', GeneratedDegreeBound X n P (if P ∈ D then z P else z' P) (if P ∈ D then e P else e' P) := fun P hP => by
    split_ifs with c
    exacts [he P c, lie_bracket_eq_zero_of_ne P (by simpa [c] using hP)]
  have map_mod_principal : ∀ i, q i ∈ X.R n 0 := fun i => hq.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨m, m1, dot_product_singleton_words⟩ := e1 n e _ r q τ (fun P h => if_pos h) chart_linear_comp_eq_transition map_mod_principal h
  obtain ⟨m', h_loc_5042, h_loc_23591⟩ := e2 n e' _ r q τ' (fun P h => if_neg (nm P h)) chart_linear_comp_eq_transition map_mod_principal h'
  have ap : ∀ g, exists_finite_valuation_test X f g = a' g + (-u) • a g := fun g => by rw [hf, Algebra.smul_def]; rfl
  have li : ∀ g, exists_simple_lie_retract X n (exists_finite_valuation_test X f) g = exists_simple_lie_retract X n a' g + (-u) • exists_simple_lie_retract X n a g := fun g => by
    simp only [exists_simple_lie_retract, ap, map_add, X.D.map_smul, smul_add, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    ring
  have lc : ∀ P ∈ D ∪ D', ∀ i g, eval_two_relation_of_algebraic_coefficients X n (if P ∈ D then z P else z' P) P i (exists_simple_lie_retract X n (exists_finite_valuation_test X f) g) = _ :=
    fun P hP i g => by rw [li, ← galois_dimension_eq X co (hz P hP), map_add, map_smul, galois_dimension_eq, galois_dimension_eq, smul_eq_mul]
  refine eq_add_of_sub_eq' (Eq.trans (by ring) (hσ n hn r q (τ' + -u * τ) hq ⟨_, chart_linear_comp_eq_transition, m' + (-u) • m, fun i => ?_, ?_⟩))
  · simp only []
    rw [Finset.sum_congr (s₁ := D ∪ D') rfl fun P hP => Finset.sum_congr rfl fun j _ => by rw [lc P hP], li]
    refine (congrArg₂ (fun x y => x + (-u) • y) (h_loc_5042 i) (m1 i)).trans ?_
    simp only [smul_add, Finset.smul_sum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib]
    abel
  · rw [dot_product_singleton_words, h_loc_23591, Matrix.trace_add, Matrix.trace_smul, mul_add, add_add_add_comm, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun P hP => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only []
    rw [lc P hP, ap, (co k F X P _ (hz P hP)).1, (co k F X P _ (hz P hP)).2.1]
    ring

theorem finite_bound_of_integral_relations (fl : witt_vector_matrix_independence_condition_1) (block_diagonal_adjoint : matrix_independence_condition) (cc : elimination_derivative_condition) (wi : witt_vector_ring) :
    Bou_101 → local_expansion_and_residue_laws → matrix_integrality_condition_2 → polynomial_direction_condition_2 → integral_extension_condition_40 → integral_matrix_hypothesis := by
  intro cl co la definable_eq cs k F _ _ _ hc X f D z N ⟨Q, hQ⟩ hp
  have := hc.field_identity_eq
  obtain ⟨z', hz', hD, hD'⟩ : ∃ z' : Place_1 k F → F, (∀ P : Place_1 k F, P.valuation_pow_degree_le_of_total_degree_le (z' P) = 1) ∧ (∀ P ∈ D, z' P = z P) ∧
      ∀ P ∉ D, z' P = P.exists_bounded_homogeneous_reduction := by
    refine ⟨fun P => if P ∈ D then z P else P.exists_bounded_homogeneous_reduction, fun P => ?_, fun P h => if_pos h, fun P h => if_neg h⟩
    by_cases h : P ∈ D
    · simpa [h] using (hp.1 P h).1
    · simpa [h] using P.rec_101 cl.algebraic_extension_condition_3
  let α : F → Place_1 k F → ℤ → k := fun g P i => P.exists_nonzero_coeff_expansion (z' P) i (g * X.D (z' P))
  refine ⟨(automorphy_factor_action (α 1) (α (X.x * f)) + automorphy_factor_action (α f) (α X.x)) / 12, fun n hn r q τ hq ⟨e, he, m, hm, hτ⟩ => ?_⟩
  obtain ⟨Y, hY, hG, ap, hT⟩ := cs k F X n z' hz'
  choose T hT auxiliary_polynomial_substitution_1 using hT
  have sp : T f + T f = T 1 * T (X.x * f) - T (X.x * f) * T 1 + (T f * T X.x - T X.x * T f) :=
    LinearMap.ext fun g => by simpa [hT] using h_arg_3240.split la X n f g
  have exists_rational_intertwiner_of_weight_vanishing : ∀ P i, i < (if P ∈ D.image id then 1 - (N : ℤ) else 0) → α f P i = 0 := fun P i hi => by
    refine ((co k F X P _ (hz' P)).2.2.2.2.1 _ _).1 ?_ i hi
    by_cases h : P ∈ D
    · simpa [h, hD P h] using (hp.1 P h).2
    · simpa [h, hD' P h] using hp.2 P h
  have ta : finite_expansion_condition (fun x i => Y.c (id x) i) (T f) n (fun x => α f (id x) 1) D N e q τ := by
    refine ⟨m, fun i => ?_, hτ.trans (congrArg _ (Finset.sum_congr rfl fun x hx => by simp [hY, hD x hx, hT, α]))⟩
    rw [hT]
    exact (hm i).trans (congrArg _ (Finset.sum_congr rfl fun x hx => by simp [hY, hD x hx]))
  have ap' : ∀ v : Place_1 k F × ℕ →₀ k, ∃ g, ∀ y : Place_1 k F × ℕ, y.1 ∉ D.image id → Y.cont_diff_and_polynomial_of_linear_generators g y = v y := fun v =>
    (ap Q v).imp fun g hg y hy => hg y fun h => hy (by simp [h, hQ])
  have sq : ∀ g, g ∈ Submodule.span k (Set.range q) ↔ ∀ P, Y.G P 0 g := fun g => by simp [hq.2, mem_place_ring_iff cl, hG]
  rcases hn.eq_or_lt with rfl | hn'
  · have valuation_bound_polynomial_eval : ∀ P e, GeneratedDegreeBound X 1 P (z' P) e → ∀ j, Y.cont_diff_and_polynomial_of_linear_generators (e (j + 1)) = Finsupp.single (P, j + 1) 1 := fun P e he j =>
      Finsupp.ext fun y => by simp [DerivationEmbeddingInvariance.coordinate_apply_eq_c, hY, special_dimension_at_place X cl co hz' he, Finsupp.single_apply, Prod.ext_iff]
    have := principal_part_basis_operator_relation fl block_diagonal_adjoint cc wi ⟨fun _ _ _ _ h => h, hq.1, fun g hg => (sq g).2 fun P l hl => by
        rw [← show polynomial_family_relation_of_det_bound (-l - 1).toNat = l by rw [polynomial_family_relation_of_det_bound]; omega]
        exact DFunLike.congr_fun hg (P, _),
      fun i P j => (sq _).1 (Submodule.subset_span ⟨i, rfl⟩) P _ (by rw [polynomial_family_relation_of_det_bound]; omega),
      fun P j => (exists_generated_degree_bound X cl co (hz' P)).elim fun e he => ⟨_, valuation_bound_polynomial_eval P e he j⟩,
      fun x hx => valuation_bound_polynomial_eval x _ (hD x hx ▸ he x hx), ap'⟩ (auxiliary_polynomial_substitution_1 f) (auxiliary_polynomial_substitution_1 1) (auxiliary_polynomial_substitution_1 X.x) (auxiliary_polynomial_substitution_1 (X.x * f)) sp exists_rational_intertwiner_of_weight_vanishing ta
    rw [show integer_index_transform 1 = 1 from rfl, Int.cast_one]
    linear_combination this / 12
  have := definable_eq k F _ _ Y n ∅ ⊤ id D e r q _ _ _ _ _ _ _ _ N τ ⟨hn, fun _ _ _ _ h => h, by simp, by simp, by simp, hq.1,
    fun g => by simp [sq], fun x hx j => ⟨trivial, fun P _ i => ?_⟩, ap'⟩
    (auxiliary_polynomial_substitution_1 f) (auxiliary_polynomial_substitution_1 1) (auxiliary_polynomial_substitution_1 X.x) (auxiliary_polynomial_substitution_1 (X.x * f)) sp (fun P i hi => exists_rational_intertwiner_of_weight_vanishing P i (by simpa using hi)) ta
  · simp only [Finset.sum_empty, mul_zero, add_zero] at this
    linear_combination this / 12
  · by_cases h : P = x
    · simp [h, hY, hD x hx, (he x hx j).2.resolve_left fun c => hn'.ne' c.1]
    · rw [if_neg fun c => h c.1]
      exact (hG P 0 _).2 (by simpa [Finsupp.single_eq_of_ne h] using (mem_place_ring_iff cl).1 (he x hx j).1 P) _
        (by rw [polynomial_family_relation_of_det_bound]; omega)

end w_arith.IntermediateFieldIndependence_2.Variants_1
