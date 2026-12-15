module

public import P.EvalEqZeroOfMappedThetaVanishing_M28054
import P.IsAlgebraicOfPolynomialRelation_M18057

@[expose] public section

open Filter
noncomputable section
namespace Ari_102.Pri_101.PrimeSubmodule
open MetricCone Ari_102.PrimeLocalAnalysis
variable {p m : ℕ} [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ) {ι : Type}

omit [Fact p.Prime] in
theorem update_preserves_fiber_exponents {k : ℕ →₀ ℤ} {a : ℕ} {u : weighted_polynomial_submodule_of_lattice_pairs p m} (hu : ∀ l, k l ≠ k a → u l = 0) :
    fiber_exponent_relation (update_index_pair a u) k k :=
  Pri_101.update_preserves_fiber_exponents (mem_weight_space_iff_support.2 fun l hl => by
    rcases eq_or_ne l a with rfl | h
    · exact Finsupp.erase_same
    · rw [Finsupp.erase_ne h]
      exact hu l hl)

omit [Fact p.Prime] in
theorem linearized_chart_bound_1 (v : weighted_polynomial_submodule_of_lattice_pairs p m) : weighted_bound_condition (map_aeval_eq_zero_of_ker_le v) := .inl (Submodule.fg_span_singleton v)

omit [Fact p.Prime] in
theorem linearized_chart_equivariant (g : fib_100 p m) (v : weighted_polynomial_submodule_of_lattice_pairs p m) : aeval_preserves_congruence g (map_aeval_eq_zero_of_ker_le v) = map_aeval_eq_zero_of_ker_le (g.1 v) := Pri_101.linearized_chart_equivariant g v

omit [Fact p.Prime] in
theorem height_condition_smul_chart {a : ℕ} {v : weighted_polynomial_submodule_of_lattice_pairs p m} (wed_100 : v a = 0) : finsupp_integer_weight_compatibility (Finsupp.single a 1) (map_aeval_eq_zero_of_ker_le v) :=
  integer_weight_of_coefficient_bounds (c := 0) <| (Submodule.span_singleton_le_iff_mem _ _).2 <| mem_weight_space_iff_support.2 fun l hl => by
    rcases eq_or_ne l a with rfl | h
    · exact wed_100
    · simp [Finsupp.single_apply, h.symm] at hl

theorem congruent_up_to_unit_of_partition {L : Type*} [CompleteValuedLattice L] {q : ℕ} {x y : ℕ → ι → Mri_100 L} (P : ι → Prop)
    (h : con_103 q (fun D (i : {i // P i}) => x D i) fun D i => y D i)
    (h' : con_103 q (fun D (i : {i // ¬ P i}) => x D i) fun D i => y D i) : con_103 q x y :=
  con_103.comparison_of_reindex_on_support P fun j => by
    by_cases hj : j
    · exact h.comp fun _ (i : {i // P i = j}) => ⟨i.1, cast i.2.symm hj⟩
    · exact h'.comp fun _ (i : {i // P i = j}) => ⟨i.1, fun hp => hj (cast i.2 hp)⟩

theorem congruent_up_to_unit_of_actions {L : Type*} [CompleteValuedLattice L] {q : ℕ} {x x' : ℕ → ι → Mri_100 L}
    {T S U : ℕ → ι → lattice_automorphism_subgroup L} {E : lattice_automorphism_subgroup L}
    (A : con_103 q (fun D i => U D i • x D i) fun D i => (T D i * S D i) • x D i)
    (B : con_103 q (fun D i => U D i • x' D i) fun D i => (T D i * S D i) • x' D i)
    (hS : ∀ D i, S D i • x D i = x D i) (hE : ∀ D i, E • x D i = x' D i)
    (hU : ∀ D i, Commute E (U D i)) :
    con_103 q (fun D i => ((T D i)⁻¹ * E * T D i) • x D i) fun D i => S D i • x' D i :=
  (con_103.ideal_morphism_transport fun D i => by simp only [mul_smul, hS]).trans <|
    (A.symm.smul fun D i => (T D i)⁻¹ * E).trans <|
    (con_103.ideal_morphism_transport fun D i => by rw [mul_smul, ← mul_smul E, (hU D i).eq, mul_smul, hE]).trans <|
    (B.smul fun D i => (T D i)⁻¹).trans <|
    con_103.ideal_morphism_transport fun D i => by rw [mul_smul, inv_smul_smul]

theorem padic_coordinate_level_condition {a : ℕ} {v : ι → weighted_polynomial_submodule_of_lattice_pairs p m} (fin : (Set.range v).Finite) (h : ∀ i, v i a = 1) :
    signed_level_condition (X.padic_value_prime_zpow a) p fun _ i => X.ζ (map_aeval_eq_zero_of_ker_le (v i)) := by
  have := fin.to_subtype
  refine signed_level_condition.comparison_of_reindex_on_support (fun i => (⟨v i, i, rfl⟩ : Set.range v)) fun j => ?_
  obtain ⟨_, i₀, rfl⟩ := j
  have e : ∀ i : {i // (⟨v i, i, rfl⟩ : Set.range v) = ⟨v i₀, i₀, rfl⟩}, v i.1 = v i₀ :=
    fun i => congrArg Subtype.val i.2
  simp only [e]
  exact (X.single_support_of_eval_eq_one (h i₀)).pro_100 _

theorem tor_smul {N : Sig_100 Ω} {y : Ω.F} (h : N.weighted_witt_matrix_condition y) (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) :
    unit_action_hom (N.tor p D t) • y = y :=
  uni_112 fun c => Sig_100.sta_104 (h c) _

theorem commute_torus_of_fixed_exponent {g : fib_100 p m} {k : ℕ →₀ ℤ} (h : fiber_exponent_relation g k k) (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) :
    Commute (X.a g) (unit_action_hom ((X.sq_box_card_le_pow k).tor p D t)) := by
  show _ * _ = _ * _
  rw [X.torsion_action_translate, X.translate_level_set_eq h]

theorem con_101 {a : ℕ} (ha : a ≠ 0) (t : ι → (padic_matrix_set_transform p)ˣ) {s : ℕ → ι → (Moc_101 Ω)ˣ} {v : ι → weighted_polynomial_submodule_of_lattice_pairs p m}
    (fin : (Set.range v).Finite) (v0 : ∀ i, v i 0 = 0) (va : ∀ i, v i a = 0)
    (s0 : ∀ D i, (X.padic_value_prime_zpow 0).com_120 (s D i).1) (uniform_bound_self_adjoint_integral_matrix : ∀ D i, (X.padic_value_prime_zpow a).com_120 (s D i).1)
    (affine_product_remainder_le : ∀ D i, Commute (X.a (update_index_pair 0 (lie_preservation_equations a))) (unit_action_hom (s D i))) :
    con_103 p (fun D i => (unit_action_hom ((X.padic_value_prime_zpow 0).tor p D (t i))⁻¹ * X.a (update_index_pair 0 (lie_preservation_equations a)) *
            unit_action_hom ((X.padic_value_prime_zpow 0).tor p D (t i))) • unit_action_hom (s D i) • X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + v i)))
      fun D i => unit_action_hom ((X.padic_value_prime_zpow a).tor p D (t i) * s D i) • X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + (lie_preservation_equations a + v i))) := by
  have arithmetic_matrix_domain_of_action : ∀ f : weighted_polynomial_submodule_of_lattice_pairs p m → weighted_polynomial_submodule_of_lattice_pairs p m, (Set.range fun i => f (v i)).Finite := fun f =>
    (fin.image f).subset (Set.range_subset_iff.2 fun i => ⟨v i, ⟨i, rfl⟩, rfl⟩)
  have e0 : ∀ i, (lie_preservation_equations 0 + v i : weighted_polynomial_submodule_of_lattice_pairs p m) 0 = 1 := fun i => by simp [v0]
  have complex_linear_part_basis : ∀ i, (lie_preservation_equations 0 + v i : weighted_polynomial_submodule_of_lattice_pairs p m) a = 0 := fun i => by
    simp [Finsupp.single_apply, ha, ha.symm, va]
  have h_loc_5979 : ∀ i, (lie_preservation_equations 0 + (lie_preservation_equations a + v i) : weighted_polynomial_submodule_of_lattice_pairs p m) 0 = 1 := fun i => by
    simp [Finsupp.single_apply, ha, ha.symm, v0]
  have ea' : ∀ i, (lie_preservation_equations 0 + (lie_preservation_equations a + v i) : weighted_polynomial_submodule_of_lattice_pairs p m) a = 1 := fun i => by
    simp [Finsupp.single_apply, ha, ha.symm, va]
  have mem_level_three_of_related : ∀ D i, (X.padic_value_prime_zpow a).weighted_witt_matrix_condition (unit_action_hom (s D i) • X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + v i))) := fun D i =>
    (uniform_bound_self_adjoint_integral_matrix D i).the_104 (X.weighted_matrix_condition_of_integer_weight (linearized_chart_bound_1 _) (height_condition_smul_chart (complex_linear_part_basis i)))
  have x0 : signed_level_condition (X.padic_value_prime_zpow 0) p fun D i => unit_action_hom (s D i) • X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + v i)) :=
    (padic_coordinate_level_condition X (arithmetic_matrix_domain_of_action (lie_preservation_equations 0 + ·)) e0).exists_adjoin_coeffs_of_valuation_cover s0
  have frame_residual : signed_level_condition (X.padic_value_prime_zpow 0) p fun D i => unit_action_hom (s D i) • X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + (lie_preservation_equations a + v i))) :=
    (padic_coordinate_level_condition X (arithmetic_matrix_domain_of_action fun w => lie_preservation_equations 0 + (lie_preservation_equations a + w)) h_loc_5979).exists_adjoin_coeffs_of_valuation_cover s0
  have distinguished_group_element : signed_level_condition (X.padic_value_prime_zpow a) p fun D i => unit_action_hom (s D i) • X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + (lie_preservation_equations a + v i))) :=
    (padic_coordinate_level_condition X (arithmetic_matrix_domain_of_action fun w => lie_preservation_equations 0 + (lie_preservation_equations a + w)) ea').exists_adjoin_coeffs_of_valuation_cover uniform_bound_self_adjoint_integral_matrix
  have A := EquivariantPrimeFamily.torsion_unit_action_mul (k := Finsupp.single 0 1) (k' := Finsupp.single a 1) x0
    (signed_level_condition.prime_condition_of_weighted_matrix mem_level_three_of_related) t
  have B := EquivariantPrimeFamily.torsion_unit_action_mul (k := Finsupp.single 0 1) (k' := Finsupp.single a 1) frame_residual distinguished_group_element t
  simp only [map_mul] at A B
  have hE : ∀ D i, X.a (update_index_pair 0 (lie_preservation_equations a)) • unit_action_hom (s D i) • X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + v i)) =
      unit_action_hom (s D i) • X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + (lie_preservation_equations a + v i))) := fun D i => by
    rw [← mul_smul, (affine_product_remainder_le D i).eq, mul_smul, X.smul_zeta_eq _ (linearized_chart_bound_1 _), linearized_chart_equivariant, transvection_apply_1, e0 i,
      one_smul, Finsupp.erase_single_ne ha.symm, add_assoc, add_comm (v i)]
  have hU : ∀ D i, Commute (X.a (update_index_pair 0 (lie_preservation_equations a)))
      (unit_action_hom ((X.sq_box_card_le_pow (Finsupp.single 0 1 + Finsupp.single a 1)).tor p D (t i))) :=
    fun D i => commute_torus_of_fixed_exponent X (update_preserves_fiber_exponents fun l hl => by
      rcases eq_or_ne l a with rfl | h
      · exact (hl (by simp [Finsupp.single_apply, ha, ha.symm])).elim
      · simp [Finsupp.single_apply, h.symm]) D (t i)
  refine (con_103.ideal_morphism_transport fun D i => by rw [map_inv]).trans <|
    (congruent_up_to_unit_of_actions (T := fun D i => unit_action_hom ((X.padic_value_prime_zpow 0).tor p D (t i)))
      (S := fun D i => unit_action_hom ((X.padic_value_prime_zpow a).tor p D (t i))) A B
      (fun D i => tor_smul (mem_level_three_of_related D i) D (t i)) hE hU).trans <|
    con_103.ideal_morphism_transport fun D i => by rw [map_mul, mul_smul]

section Right
open Classical in
def exists_intertwining_endomorphism (𝔞 : List (ℕ × (ι → padic_matrix_set_transform p))) (D : ℕ) (i : ι) : (Moc_101 Ω)ˣ :=
  (𝔞.map fun l => if h : l.2 i = 0 then 1 else (X.padic_value_prime_zpow l.1).tor p D (Units.mk0 _ h)).prod
open Classical in
def exi_110 (m : ℕ) (𝔞 : List (ℕ × (ι → padic_matrix_set_transform p))) (i : ι) : weighted_polynomial_submodule_of_lattice_pairs p m :=
  (𝔞.map fun l => if l.2 i = 0 then 0 else lie_preservation_equations l.1).sum
def rhs (𝔞 : List (ℕ × (ι → padic_matrix_set_transform p))) (D : ℕ) (i : ι) : Ω.F :=
  unit_action_hom (exists_intertwining_endomorphism X 𝔞 D i) • X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + exi_110 m 𝔞 i))

variable {𝔞 h_arg_5467 : List (ℕ × (ι → padic_matrix_set_transform p))} {l : ℕ × (ι → padic_matrix_set_transform p)} {i : ι}
theorem intertwiner_cons_eq (h : l.2 i = 0) (D : ℕ) : exists_intertwining_endomorphism X (l :: 𝔞) D i = exists_intertwining_endomorphism X 𝔞 D i := by
  simp [exists_intertwining_endomorphism, h]
theorem intertwiner_cons_eq_torsion_mul (h : l.2 i ≠ 0) (D : ℕ) :
    exists_intertwining_endomorphism X (l :: 𝔞) D i = (X.padic_value_prime_zpow l.1).tor p D (Units.mk0 _ h) * exists_intertwining_endomorphism X 𝔞 D i := by
  simp [exists_intertwining_endomorphism, h]
theorem reduction_cons_of_ne (h : l.2 i = 0) : exi_110 m (l :: 𝔞) i = exi_110 m 𝔞 i := by
  simp [exi_110, h]
theorem reduction_cons_of_eq (h : l.2 i ≠ 0) : exi_110 m (l :: 𝔞) i = lie_preservation_equations l.1 + exi_110 m 𝔞 i := by
  simp [exi_110, h]

theorem finite_range_local_reduction (𝔞 : List (ℕ × (ι → padic_matrix_set_transform p))) : (Set.range (exi_110 m 𝔞)).Finite := by
  induction 𝔞 with
  | nil => exact (Set.finite_singleton 0).subset (Set.range_subset_iff.2 fun i => by simp [exi_110])
  | cons l 𝔞 ih =>
    refine (ih.union (ih.image (lie_preservation_equations l.1 + ·))).subset (Set.range_subset_iff.2 fun i => ?_)
    by_cases h : l.2 i = 0
    · exact .inl ⟨i, (reduction_cons_of_ne h).symm⟩
    · exact .inr ⟨_, ⟨i, rfl⟩, (reduction_cons_of_eq h).symm⟩

theorem reduction_indicator_apply {a : ℕ} (h : ∀ l ∈ 𝔞, l.1 ≠ a) (i : ι) : exi_110 m 𝔞 i a = 0 := by
  induction 𝔞 with
  | nil => simp [exi_110]
  | cons l 𝔞 ih =>
    have ih := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    by_cases hl : l.2 i = 0
    · rw [reduction_cons_of_ne hl, ih]
    · rw [reduction_cons_of_eq hl, Finsupp.add_apply, ih, add_zero]
      simp [Finsupp.single_apply, h l (by simp)]

theorem intertwining_endomorphism_property {P : (Moc_101 Ω)ˣ → Prop} (one : P 1) (mul : ∀ u u', P u → P u' → P (u * u'))
    {D : ℕ} (tor : ∀ l ∈ 𝔞, ∀ t, P ((X.padic_value_prime_zpow l.1).tor p D t)) (i : ι) : P (exists_intertwining_endomorphism X 𝔞 D i) := by
  unfold exists_intertwining_endomorphism
  refine List.prod_induction P mul one fun u hu => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hu
  split_ifs
  exacts [one, tor l hl _]

theorem intertwiner_mem_compatible_locus (a D : ℕ) (i : ι) : (X.padic_value_prime_zpow a).com_120 (exists_intertwining_endomorphism X 𝔞 D i).1 :=
  intertwining_endomorphism_property X (P := fun u => (X.padic_value_prime_zpow a).com_120 u.1) (fun _ => Commute.one_right _)
    (fun _ _ h h' => h.mul h') (fun l _ t => X.finite_family_matrix_compatible _ _ _) i

theorem intertwiner_unit_action {a : ℕ} (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0) (ha : ∀ l ∈ 𝔞, l.1 ≠ a) (D : ℕ) (i : ι) :
    Commute (X.a (update_index_pair 0 (lie_preservation_equations a))) (unit_action_hom (exists_intertwining_endomorphism X 𝔞 D i)) :=
  intertwining_endomorphism_property X (P := fun u => Commute (X.a (update_index_pair 0 (lie_preservation_equations a))) (unit_action_hom u))
    (by rw [map_one]; exact Commute.one_right _)
    (fun _ _ h h' => by rw [map_mul]; exact h.mul_right h')
    (fun l hl t => commute_torus_of_fixed_exponent X (k := Finsupp.single l.1 1) (update_preserves_fiber_exponents fun l' hl' => by
      rcases eq_or_ne l' a with rfl | h
      · exact (hl' (by simp [Finsupp.single_apply, h0 l hl, ha l hl])).elim
      · simp [Finsupp.single_apply, h.symm]) D t) i

theorem signed_level_rhs (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0) : signed_level_condition (X.padic_value_prime_zpow 0) p (rhs X 𝔞) :=
  (padic_coordinate_level_condition X (v := fun i => lie_preservation_equations 0 + exi_110 m 𝔞 i)
    (((finite_range_local_reduction 𝔞).image (lie_preservation_equations 0 + ·)).subset
      (Set.range_subset_iff.2 fun i => ⟨_, ⟨i, rfl⟩, rfl⟩))
    fun i => by simp [reduction_indicator_apply h0]).exists_adjoin_coeffs_of_valuation_cover fun D i => intertwiner_mem_compatible_locus X 0 D i

theorem rhs_perm (h : 𝔞.Perm h_arg_5467) (D : ℕ) (i : ι) : rhs X 𝔞 D i = rhs X h_arg_5467 D i := by
  have wed_100 : exi_110 m 𝔞 i = exi_110 m h_arg_5467 i := by
    unfold exi_110
    exact (h.map _).sum_eq
  have ht : exists_intertwining_endomorphism X 𝔞 D i = exists_intertwining_endomorphism X h_arg_5467 D i := by
    unfold exists_intertwining_endomorphism
    refine (h.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun l l' => ?_))
    split_ifs <;> first | exact .one_left _ | exact .one_right _ |
      exact Commute.units_val_iff.1 (X.finite_family_matrix_compatible _ _ _ _)
  unfold rhs
  rw [wed_100, ht]

theorem rhs_cons_comparison (h0 : ∀ l' ∈ l :: 𝔞, l'.1 ≠ 0) (ha : ∀ l' ∈ 𝔞, l'.1 ≠ l.1) :
    con_103 p (fun D i => X.recursive_weight_bound 0 (lie_preservation_equations l.1) D (l.2 i) • rhs X 𝔞 D i) (rhs X (l :: 𝔞)) := by
  have h_loc_23187 : ∀ l' ∈ 𝔞, l'.1 ≠ 0 := fun l' hl' => h0 l' (List.mem_cons_of_mem _ hl')
  refine congruent_up_to_unit_of_partition (fun i => l.2 i = 0) (con_103.ideal_morphism_transport fun D i => ?_) ?_
  · rw [i.2, X.recursive_weight_bound_zero, one_smul, rhs, rhs, intertwiner_cons_eq X i.2, reduction_cons_of_ne i.2]
  · have S := con_101 X (h0 l (by simp)) (fun i : {i // ¬ l.2 i = 0} => Units.mk0 _ i.2)
      (s := fun D i => exists_intertwining_endomorphism X 𝔞 D i.1) (v := fun i => exi_110 m 𝔞 i.1)
      ((finite_range_local_reduction 𝔞).subset (Set.range_subset_iff.2 fun i => ⟨i.1, rfl⟩))
      (fun i => reduction_indicator_apply h_loc_23187 i.1) (fun i => reduction_indicator_apply ha i.1) (fun D i => intertwiner_mem_compatible_locus X 0 D i.1)
      (fun D i => intertwiner_mem_compatible_locus X l.1 D i.1) (fun D i => intertwiner_unit_action X h_loc_23187 ha D i.1)
    refine (con_103.ideal_morphism_transport fun D i => ?_).trans (S.trans (con_103.ideal_morphism_transport fun D i => ?_))
    · rw [EquivariantPrimeFamily.recursive_weight_bound, dite_eq_right i.2]
      rfl
    · rw [rhs, intertwiner_cons_eq_torsion_mul X i.2, reduction_cons_of_eq i.2]
end Right

end Ari_102.Pri_101.PrimeSubmodule
