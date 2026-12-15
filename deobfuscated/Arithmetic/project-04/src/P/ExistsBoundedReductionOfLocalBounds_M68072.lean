module

public import P.EvalEqZeroOfMappedThetaVanishing_M28054

@[expose] public section

open Filter
noncomputable section
namespace Ari_102.Pri_101.PrimeSubmodule
open MetricCone Ari_102.PrimeLocalAnalysis
variable {p m : ℕ} [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ) {ι : Type}

omit [Fact p.Prime] in
theorem mem_weight_space_iff_support {k : ℕ →₀ ℤ} {c : ℤ} {v : weighted_polynomial_submodule_of_lattice_pairs p m} : v ∈ weighted_bounds_of_coefficients p m k c ↔ ∀ l, k l ≠ c → v l = 0 :=
  Finsupp.mem_supported' _ _

omit [Fact p.Prime] in
theorem galois_translate_mem_bounds {k : ℕ →₀ ℤ} {a : ℕ} {u : weighted_polynomial_submodule_of_lattice_pairs p m} (hu : ∀ l, k l ≠ k a → u l = 0) {c : ℤ} {v : weighted_polynomial_submodule_of_lattice_pairs p m}
    (wed_100 : v ∈ weighted_bounds_of_coefficients p m k c) : galois_translate a u v ∈ weighted_bounds_of_coefficients p m k c := by
  rw [mem_weight_space_iff_support] at wed_100 ⊢
  intro l hl
  rw [galois_translate_eq_add, Finsupp.add_apply, Finsupp.smul_apply, wed_100 l hl, zero_add]
  by_cases ha : k a = c
  · rw [Finsupp.erase_apply, hu l (ha ▸ hl), ite_self, _root_.smul_zero]
  · rw [wed_100 a ha, _root_.zero_smul]

omit [Fact p.Prime] in
theorem update_preserves_fiber_exponents {k : ℕ →₀ ℤ} {a : ℕ} {u : weighted_polynomial_submodule_of_lattice_pairs p m} (hu : ∀ l, k l ≠ k a → u l = 0) : fiber_exponent_relation (update_index_pair a u) k k := by
  intro c
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun v wed_100 => galois_translate_mem_bounds hu wed_100) fun v wed_100 => ?_
  refine ⟨galois_translate a (-u) v, galois_translate_mem_bounds (fun l hl => by rw [Finsupp.neg_apply, hu l hl, neg_zero]) wed_100, ?_⟩
  have := galois_translate_neg_cancel a (-u) v
  rwa [neg_neg] at this

omit [Fact p.Prime] in
theorem linearized_chart_bound_1 (v : weighted_polynomial_submodule_of_lattice_pairs p m) : weighted_bound_condition (map_aeval_eq_zero_of_ker_le v) := Or.inl (Submodule.fg_span_singleton v)

omit [Fact p.Prime] in
theorem linearized_chart_equivariant (g : fib_100 p m) (v : weighted_polynomial_submodule_of_lattice_pairs p m) : aeval_preserves_congruence g (map_aeval_eq_zero_of_ker_le v) = map_aeval_eq_zero_of_ker_le (g.1 v) := by
  rw [aeval_preserves_congruence, Submodule.map_span, Set.image_singleton]; rfl

omit [Fact p.Prime] in
theorem height_condition_smul_chart {a : ℕ} {v : weighted_polynomial_submodule_of_lattice_pairs p m} (wed_100 : v a = 0) : finsupp_integer_weight_compatibility (Finsupp.single a 1) (map_aeval_eq_zero_of_ker_le v) := by
  have h : map_aeval_eq_zero_of_ker_le v ≤ weighted_bounds_of_coefficients p m (Finsupp.single a 1) 0 := by
    rw [Submodule.span_singleton_le_iff_mem, mem_weight_space_iff_support]
    intro l hl
    rwa [show l = a from by_contra fun e => hl (Finsupp.single_eq_of_ne e)]
  exact le_antisymm (le_iSup_of_le 0 (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)

theorem congruent_up_to_unit_of_partition {L : Type*} [CompleteValuedLattice L] {q : ℕ} {x y : ℕ → ι → Mri_100 L} (P : ι → Prop)
    (h : con_103 q (fun D (i : {i // P i}) => x D i) fun D i => y D i)
    (h' : con_103 q (fun D (i : {i // ¬ P i}) => x D i) fun D i => y D i) : con_103 q x y := by
  refine con_103.comparison_of_reindex_on_support P fun j => ?_
  by_cases hj : j
  · exact h.comp fun _ (i : {i // P i = j}) => ⟨i.1, i.2.mpr hj⟩
  · exact h'.comp fun _ (i : {i // P i = j}) => ⟨i.1, fun hi => hj (i.2.mp hi)⟩

theorem congruent_up_to_unit_of_actions {L : Type*} [CompleteValuedLattice L] {q : ℕ} {x x' : ℕ → ι → Mri_100 L} {T S U : ℕ → ι → lattice_automorphism_subgroup L} {E : lattice_automorphism_subgroup L}
    (A : con_103 q (fun D i => U D i • x D i) fun D i => (T D i * S D i) • x D i)
    (B : con_103 q (fun D i => U D i • x' D i) fun D i => (T D i * S D i) • x' D i)
    (hS : ∀ D i, S D i • x D i = x D i) (hE : ∀ D i, E • x D i = x' D i) (hU : ∀ D i, Commute E (U D i)) :
    con_103 q (fun D i => ((T D i)⁻¹ * E * T D i) • x D i) fun D i => S D i • x' D i := by
  refine (con_103.ideal_morphism_transport fun D i => ?_).trans ((A.symm.smul fun D i => (T D i)⁻¹ * E).trans
    ((con_103.ideal_morphism_transport fun D i => ?_).trans ((B.smul fun D i => (T D i)⁻¹).trans (con_103.ideal_morphism_transport fun D i => ?_))))
  · rw [mul_smul (T D i), hS, mul_smul _ (T D i)]
  · rw [mul_smul, ← mul_smul E, (hU D i).eq, mul_smul, hE]
  · rw [mul_smul, inv_smul_smul]

theorem padic_coordinate_level_condition {a : ℕ} {v : ι → weighted_polynomial_submodule_of_lattice_pairs p m} (fin : (Set.range v).Finite) (h : ∀ i, v i a = 1) :
    signed_level_condition (X.padic_value_prime_zpow a) p fun _ i => X.ζ (map_aeval_eq_zero_of_ker_le (v i)) := by
  have := fin.to_subtype
  refine signed_level_condition.comparison_of_reindex_on_support (fun i => (⟨v i, i, rfl⟩ : Set.range v)) ?_
  rintro ⟨_, i₀, rfl⟩
  have e : (fun (_ : ℕ) (i : {i // (⟨v i, i, rfl⟩ : Set.range v) = ⟨v i₀, i₀, rfl⟩}) => X.ζ (map_aeval_eq_zero_of_ker_le (v i))) =
      fun _ _ => X.ζ (map_aeval_eq_zero_of_ker_le (v i₀)) := by
    funext _ i
    rw [show v i = v i₀ from congrArg Subtype.val i.2]
  rw [e]
  exact (X.single_support_of_eval_eq_one (h i₀)).pro_100 _

theorem tor_smul {N : Sig_100 Ω} {y : Ω.F} (h : N.weighted_witt_matrix_condition y) (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) : unit_action_hom (N.tor p D t) • y = y :=
  uni_112 fun a => Sig_100.sta_104 (h a) _

theorem commute_torus_of_fixed_exponent {g : fib_100 p m} {k : ℕ →₀ ℤ} (h : fiber_exponent_relation g k k) (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) :
    Commute (X.a g) (unit_action_hom ((X.sq_box_card_le_pow k).tor p D t)) := by
  rw [commute_iff_eq, X.torsion_action_translate, X.translate_level_set_eq h]

theorem con_101 {a : ℕ} (ha : a ≠ 0) (t : ι → (padic_matrix_set_transform p)ˣ) {s : ℕ → ι → (Moc_101 Ω)ˣ} {v : ι → weighted_polynomial_submodule_of_lattice_pairs p m}
    (fin : (Set.range v).Finite) (v0 : ∀ i, v i 0 = 0) (va : ∀ i, v i a = 0)
    (s0 : ∀ D i, (X.padic_value_prime_zpow 0).com_120 (s D i).1) (uniform_bound_self_adjoint_integral_matrix : ∀ D i, (X.padic_value_prime_zpow a).com_120 (s D i).1)
    (affine_product_remainder_le : ∀ D i, Commute (X.a (update_index_pair 0 (lie_preservation_equations a))) (unit_action_hom (s D i))) :
    con_103 p (fun D i => (unit_action_hom ((X.padic_value_prime_zpow 0).tor p D (t i))⁻¹ * X.a (update_index_pair 0 (lie_preservation_equations a)) * unit_action_hom ((X.padic_value_prime_zpow 0).tor p D (t i))) •
            unit_action_hom (s D i) • X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + v i)))
      fun D i => unit_action_hom ((X.padic_value_prime_zpow a).tor p D (t i) * s D i) • X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + (lie_preservation_equations a + v i))) := by
  have fixed_subfield : signed_level_condition (X.padic_value_prime_zpow 0) p fun D i => unit_action_hom (s D i) • X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + v i)) :=
    (padic_coordinate_level_condition X (v := fun i => lie_preservation_equations 0 + v i)
      ((fin.image (lie_preservation_equations 0 + ·)).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩)) fun i => by simp [v0]).exists_adjoin_coeffs_of_valuation_cover s0
  have local_bracket_compatibility : ∀ D i, (X.padic_value_prime_zpow a).weighted_witt_matrix_condition (unit_action_hom (s D i) • X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + v i))) := fun D i =>
    (uniform_bound_self_adjoint_integral_matrix D i).the_104 (X.weighted_matrix_condition_of_integer_weight (linearized_chart_bound_1 _) (height_condition_smul_chart (by simp [va, ha])))
  have arithmetic_matrix_domain_of_action : (Set.range fun i => lie_preservation_equations 0 + (lie_preservation_equations a + v i)).Finite :=
    (fin.image fun w => lie_preservation_equations 0 + (lie_preservation_equations a + w)).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩)
  have period_function_space := (padic_coordinate_level_condition X (a := 0) arithmetic_matrix_domain_of_action fun i => by simp [v0, ha]).exists_adjoin_coeffs_of_valuation_cover s0
  have EquivariantPeriodMap := (padic_coordinate_level_condition X (a := a) arithmetic_matrix_domain_of_action fun i => by simp [va, ha]).exists_adjoin_coeffs_of_valuation_cover uniform_bound_self_adjoint_integral_matrix
  have hE : ∀ D i, X.a (update_index_pair 0 (lie_preservation_equations a)) • unit_action_hom (s D i) • X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + v i)) =
      unit_action_hom (s D i) • X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + (lie_preservation_equations a + v i))) := fun D i => by
    rw [← mul_smul, (affine_product_remainder_le D i).eq, mul_smul, X.smul_zeta_eq _ (linearized_chart_bound_1 _), linearized_chart_equivariant, transvection_apply_1]
    congr 3
    rw [Finsupp.erase_single_ne ha.symm]
    simp [v0, add_assoc, add_comm (v i)]
  have hT : ∀ D r, Commute (X.a (update_index_pair 0 (lie_preservation_equations a)))
      (unit_action_hom ((X.sq_box_card_le_pow (Finsupp.single 0 1 + Finsupp.single a 1)).tor p D r)) := by
    refine commute_torus_of_fixed_exponent X (update_preserves_fiber_exponents fun l hl => Finsupp.single_eq_of_ne ?_)
    rintro rfl
    simp [ha] at hl
  have A := EquivariantPrimeFamily.torsion_unit_action_mul fixed_subfield (signed_level_condition.prime_condition_of_weighted_matrix local_bracket_compatibility) t
  have B := EquivariantPrimeFamily.torsion_unit_action_mul period_function_space EquivariantPeriodMap t
  simp only [map_mul, map_inv] at A B ⊢
  exact (congruent_up_to_unit_of_actions A B (fun D i => tor_smul (local_bracket_compatibility D i) D (t i)) hE fun D i => hT D (t i)).trans
    (con_103.ideal_morphism_transport fun D i => (mul_smul _ _ _).symm)

section Right
open Classical in
def exists_intertwining_endomorphism (𝔞 : List (ℕ × (ι → padic_matrix_set_transform p))) (D : ℕ) (i : ι) : (Moc_101 Ω)ˣ :=
  (𝔞.map fun l => if h : l.2 i = 0 then 1 else (X.padic_value_prime_zpow l.1).tor p D (Units.mk0 _ h)).prod
open Classical in
def exi_110 (m : ℕ) (𝔞 : List (ℕ × (ι → padic_matrix_set_transform p))) (i : ι) : weighted_polynomial_submodule_of_lattice_pairs p m := (𝔞.map fun l => if l.2 i = 0 then 0 else lie_preservation_equations l.1).sum
def rhs (𝔞 : List (ℕ × (ι → padic_matrix_set_transform p))) (D : ℕ) (i : ι) : Ω.F := unit_action_hom (exists_intertwining_endomorphism X 𝔞 D i) • X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + exi_110 m 𝔞 i))

variable {𝔞 h_arg_5467 : List (ℕ × (ι → padic_matrix_set_transform p))} {l : ℕ × (ι → padic_matrix_set_transform p)} {i : ι}
theorem intertwiner_cons_eq (h : l.2 i = 0) (D : ℕ) : exists_intertwining_endomorphism X (l :: 𝔞) D i = exists_intertwining_endomorphism X 𝔞 D i := by simp [exists_intertwining_endomorphism, h]
theorem intertwiner_cons_eq_torsion_mul (h : l.2 i ≠ 0) (D : ℕ) :
    exists_intertwining_endomorphism X (l :: 𝔞) D i = (X.padic_value_prime_zpow l.1).tor p D (Units.mk0 _ h) * exists_intertwining_endomorphism X 𝔞 D i := by simp [exists_intertwining_endomorphism, h]
theorem reduction_cons_of_ne (h : l.2 i = 0) : exi_110 m (l :: 𝔞) i = exi_110 m 𝔞 i := by simp [exi_110, h]
theorem reduction_cons_of_eq (h : l.2 i ≠ 0) : exi_110 m (l :: 𝔞) i = lie_preservation_equations l.1 + exi_110 m 𝔞 i := by simp [exi_110, h]

theorem finite_range_local_reduction (𝔞 : List (ℕ × (ι → padic_matrix_set_transform p))) : (Set.range (exi_110 m 𝔞)).Finite := by
  induction 𝔞 with
  | nil => exact (Set.finite_singleton 0).subset (by rintro _ ⟨i, rfl⟩; rfl)
  | cons l 𝔞 ih =>
    refine (ih.union (ih.image (lie_preservation_equations l.1 + ·))).subset ?_
    rintro _ ⟨i, rfl⟩
    by_cases h : l.2 i = 0
    · exact Or.inl ⟨i, (reduction_cons_of_ne h).symm⟩
    · exact Or.inr ⟨_, ⟨i, rfl⟩, (reduction_cons_of_eq h).symm⟩

theorem reduction_indicator_apply {a : ℕ} (h : ∀ l ∈ 𝔞, l.1 ≠ a) (i : ι) : exi_110 m 𝔞 i a = 0 := by
  induction 𝔞 with
  | nil => rfl
  | cons l 𝔞 ih =>
    have ih := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    by_cases hl : l.2 i = 0
    · rwa [reduction_cons_of_ne hl]
    · rw [reduction_cons_of_eq hl, Finsupp.add_apply, ih, Finsupp.single_eq_of_ne (h l List.mem_cons_self).symm, add_zero]

theorem intertwining_endomorphism_property {P : (Moc_101 Ω)ˣ → Prop} (one : P 1) (mul : ∀ u u', P u → P u' → P (u * u')) {D : ℕ}
    (tor : ∀ l ∈ 𝔞, ∀ t, P ((X.padic_value_prime_zpow l.1).tor p D t)) (i : ι) : P (exists_intertwining_endomorphism X 𝔞 D i) := by
  refine List.prod_induction P mul one fun u hu => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hu
  split_ifs
  exacts [one, tor l hl _]

theorem intertwiner_mem_compatible_locus (a D : ℕ) (i : ι) : (X.padic_value_prime_zpow a).com_120 (exists_intertwining_endomorphism X 𝔞 D i).1 :=
  intertwining_endomorphism_property X (P := fun u => (X.padic_value_prime_zpow a).com_120 u.1) (fun _ => Commute.one_right _) (fun _ _ => Sig_100.com_120.mul)
    (fun _ _ _ => X.finite_family_matrix_compatible _ _ _) i

theorem intertwiner_unit_action {a : ℕ} (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0) (ha : ∀ l ∈ 𝔞, l.1 ≠ a) (D : ℕ) (i : ι) :
    Commute (X.a (update_index_pair 0 (lie_preservation_equations a))) (unit_action_hom (exists_intertwining_endomorphism X 𝔞 D i)) := by
  refine intertwining_endomorphism_property X (P := fun u => Commute (X.a (update_index_pair 0 (lie_preservation_equations a))) (unit_action_hom u)) (by simp)
    (fun u u' h h' => by rw [map_mul]; exact h.mul_right h') (fun l hl t => ?_) i
  refine commute_torus_of_fixed_exponent X (update_preserves_fiber_exponents fun b hb => Finsupp.single_eq_of_ne ?_) D t
  rintro rfl
  exact hb (by rw [Finsupp.single_eq_of_ne (ha l hl).symm, Finsupp.single_eq_of_ne (h0 l hl).symm])

theorem signed_level_rhs (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0) : signed_level_condition (X.padic_value_prime_zpow 0) p (rhs X 𝔞) :=
  (padic_coordinate_level_condition X (v := fun i => lie_preservation_equations 0 + exi_110 m 𝔞 i)
    (((finite_range_local_reduction 𝔞).image (lie_preservation_equations 0 + ·)).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩))
    fun i => by simp [reduction_indicator_apply h0]).exists_adjoin_coeffs_of_valuation_cover fun D i => intertwiner_mem_compatible_locus X 0 D i

theorem rhs_perm (h : 𝔞.Perm h_arg_5467) (D : ℕ) (i : ι) : rhs X 𝔞 D i = rhs X h_arg_5467 D i := by
  have wed_100 : exi_110 m 𝔞 i = exi_110 m h_arg_5467 i := (h.map _).sum_eq
  have ht : exists_intertwining_endomorphism X 𝔞 D i = exists_intertwining_endomorphism X h_arg_5467 D i := by
    refine (h.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun l l' => ?_))
    split_ifs
    · exact Commute.one_left _
    · exact Commute.one_left _
    · exact Commute.one_right _
    · exact Commute.units_val_iff.1 (X.finite_family_matrix_compatible _ _ _ _)
  rw [rhs, rhs, wed_100, ht]

theorem rhs_cons_comparison (h0 : ∀ l' ∈ l :: 𝔞, l'.1 ≠ 0) (ha : ∀ l' ∈ 𝔞, l'.1 ≠ l.1) :
    con_103 p (fun D i => X.recursive_weight_bound 0 (lie_preservation_equations l.1) D (l.2 i) • rhs X 𝔞 D i) (rhs X (l :: 𝔞)) := by
  have h_loc_23187 : ∀ l' ∈ 𝔞, l'.1 ≠ 0 := fun l' hl' => h0 l' (List.mem_cons_of_mem _ hl')
  refine congruent_up_to_unit_of_partition (fun i => l.2 i = 0) (con_103.ideal_morphism_transport fun D i => ?_) ?_
  · rw [rhs, rhs, intertwiner_cons_eq X i.2, reduction_cons_of_ne i.2, i.2, X.recursive_weight_bound_zero, one_smul]
  · have S := con_101 X (ι := {i // ¬ l.2 i = 0}) (h0 l List.mem_cons_self) (fun i => Units.mk0 _ i.2)
      (s := fun D i => exists_intertwining_endomorphism X 𝔞 D i) (v := fun i => exi_110 m 𝔞 i)
      ((finite_range_local_reduction 𝔞).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)) (fun i => reduction_indicator_apply h_loc_23187 _)
      (fun i => reduction_indicator_apply ha _) (fun D i => intertwiner_mem_compatible_locus X _ D _) (fun D i => intertwiner_mem_compatible_locus X _ D _)
      fun D i => intertwiner_unit_action X h_loc_23187 ha D _
    refine (con_103.ideal_morphism_transport fun D i => ?_).trans (S.trans (con_103.ideal_morphism_transport fun D i => ?_))
    · rw [EquivariantPrimeFamily.recursive_weight_bound, dite_eq_right i.2, rhs]
    · rw [rhs, intertwiner_cons_eq_torsion_mul X i.2, reduction_cons_of_eq i.2]
end Right

end Ari_102.Pri_101.PrimeSubmodule
