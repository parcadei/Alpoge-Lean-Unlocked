import P.DifferentialHeightData_M88368
set_option autoImplicit false
set_option pp.maxSteps 40
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.block_matrix_data
open Matrix MvPowerSeries finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations
variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {p : ℕ} {x : T.X} {I : FiniteRelationWitnesses m} {τ : determinant_product_equations T}

theorem compatible_lift_of_weighted_relations {σ : Type} {A A' B B' U U' Z Z' : MvPowerSeries σ ℂ} (a : CompatibleRingLift V A) (a' : CompatibleRingLift V A') (b : CompatibleRingLift V B) (b' : CompatibleRingLift V B')
    (u : CompatibleRingLift V U) (u' : CompatibleRingLift V U') (z : CompatibleRingLift V Z) (z' : CompatibleRingLift V Z') (h1 : WeightedIrreducibilityBounds V (A * B - U)) (h2 : WeightedIrreducibilityBounds V (A' * B' - U'))
    (h3 : WeightedIrreducibilityBounds V (U * B' * Z - U' * B * Z')) (h4 : ¬ WeightedIrreducibilityBounds V (B * B')) : WeightedIrreducibilityBounds V (A * Z - A' * Z') := by
  have li : ∀ {F : MvPowerSeries σ ℂ}, CompatibleRingLift V F → ∃ G, MvPowerSeries.map V.subtype G = F := fun h => ⟨fun a => ⟨_, h a⟩, rfl⟩
  have cont_diff_at_smul_fderiv_apply : ∀ G : MvPowerSeries σ V, WeightedIrreducibilityBounds V (MvPowerSeries.map V.subtype G) ↔ MvPowerSeries.map (IsLocalRing.residue V) G = 0 :=
    fun G => (forall_congr' fun a => ((IsLocalRing.residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _)).symm).trans
      MvPowerSeries.ext_iff.symm
  obtain ⟨⟨A, rfl⟩, ⟨A', rfl⟩, ⟨B, rfl⟩, ⟨B', rfl⟩, ⟨U, rfl⟩, ⟨U', rfl⟩, ⟨Z, rfl⟩, Z', rfl⟩ :=
    And.intro (li a) (And.intro (li a') (And.intro (li b) (And.intro (li b') (And.intro (li u) (And.intro (li u')
      (And.intro (li z) (li z')))))))
  simp only [← map_mul, ← map_sub, cont_diff_at_smul_fderiv_apply] at h1 h2 h3 h4 ⊢
  simp only [map_mul, map_sub] at h1 h2 h3 h4 ⊢
  refine (mul_eq_zero.1 ?_).resolve_left h4
  linear_combination MvPowerSeries.map (IsLocalRing.residue V) B' * MvPowerSeries.map (IsLocalRing.residue V) Z * h1 -
    MvPowerSeries.map (IsLocalRing.residue V) B * MvPowerSeries.map (IsLocalRing.residue V) Z' * h2 + h3
theorem list_condition_of_valuation (inj : ratio_data_of_finite_fiber_images) (cmp : general_type_finite_sup_condition) : bounded_tower_monodromy_comparison := by
  intro T m _ V p κ _ _ _ r _ G _ R _ x s δ Φ φ F h t I τ c bounded_relation_complexity_of_section_coordinate
  have weighted_polynomial_degree := (inj T m V p G _).2 I τ c
  have key : ∀ L : List (Fin T.n), ∃ s' Φ', Int_100 s' (L.map δ).prod Φ' ∧ s' • (L.map δ).prod • t • x = t • x ∧
      separates_subsets Φ' r r (L.map φ).prod τ := fun L => by
    induction L with
    | nil => exact ⟨1, AlgEquiv.refl, fun y f => by simp, by simp, fun a => ⟨(weighted_polynomial_degree a).1, fun u b e => (weighted_polynomial_degree (a * b - u)).2.2
        ((R.1 _).1 (by rw [map_sub, map_mul]; exact sub_eq_zero.2 e))⟩⟩
    | cons j L ih =>
      obtain ⟨s', Φ', h1, h2, h3⟩ := ih
      have fx : s j • δ j • t • x = t • x := by rw [T.adjoint_commutator_estimate, smul_comm, (F.fix.2 j).1]
      have e : ∀ y : T.X, (s' * s j) • ((j :: L).map δ).prod • y = s' • (L.map δ).prod • s j • δ j • y := fun y => by
        rw [List.map_cons, List.prod_cons, (Commute.list_prod_right _ _ (List.forall_mem_map.2 fun i _ => (F.fix.2 i).2 j)).eq,
          mul_smul, mul_smul, T.adjoint_commutator_estimate]
      exact ⟨s' * s j, Φ'.trans (Φ j), fun y f => by rw [e]; exact ((F.pf j).pb y _).trans (h1 _ f), by rw [e, fx, h2],
        cmp T m m V p κ κ r r G G R R m κ r (s j) (δ j) (Φ j) (φ j) _ I τ Φ' _ I τ (F.pf j).pb c
          ((F.pf j).reg 1 (one_mem _) 1 (one_mem _) _ _ I τ (by rw [one_mul, mul_one]; exact (F.pf j).pb) c
            (by rw [one_mul, mul_one, fx]; exact c.1)) (fx.symm ▸ c) h3⟩
  obtain ⟨s', Φ', h1, h2, h3⟩ := key (List.finRange T.n)
  rw [← List.ofFn_eq_map] at h1 h2 h3
  generalize (List.ofFn φ).prod = ψ at h h3
  have fr : ∀ a : κ, ∃ u b, r b ≠ 0 ∧ a * r b = r u := fun a => by
    obtain ⟨u, b, rfl⟩ := R.2 a
    by_cases z : r b = 0
    · exact ⟨0, 1, by simp, by simp [z]⟩
    · exact ⟨u, b, z, div_mul_cancel₀ _ z⟩
  refine ⟨s', Φ', ⟨c, bounded_relation_complexity_of_section_coordinate⟩, ⟨h1, h2⟩, fun i => ⟨(h3 (projective_filtration_family m V i)).1, fun j => ?_⟩⟩
  obtain ⟨u, b, exi_122, e⟩ := fr (ψ (r (projective_filtration_family m V i)))
  obtain ⟨u', b', h_loc_8465, e'⟩ := fr (ψ (r (projective_filtration_family m V j)))
  have id : ψ (r (projective_filtration_family m V i)) * r (projective_filtration_family m V j) ^ p = r (projective_filtration_family m V i) ^ p * ψ (r (projective_filtration_family m V j)) := by
    by_cases z : r (projective_filtration_family m V j) = 0
    · rw [z, map_zero, zero_pow G.1.ne_zero, mul_zero, mul_zero]
    · rw [← div_eq_div_iff ((map_ne_zero ψ).2 z) (pow_ne_zero p z), ← map_div₀, h, div_pow]
  have shifted_commutator_sandwich_eq_zero := (h3 _).2 _ _ e
  have mul_106 := (h3 _).2 _ _ e'
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : WeightedIrreducibilityBounds V (τ (u.1 * b'.1 * m.z j ^ p - u'.1 * b.1 * m.z i ^ p)) :=
    (weighted_polynomial_degree (u * b' * projective_filtration_family m V j ^ p - u' * b * projective_filtration_family m V i ^ p)).2.2 ((R.1 _).1 (by
      simp only [map_sub, map_mul, map_pow, ← e, ← e']; linear_combination r b * r b' * id))
  have scaled_product_le_scaled_sq : ¬ WeightedIrreducibilityBounds V (τ (b.1 * b'.1)) := fun z => mul_ne_zero exi_122 h_loc_8465 ((map_mul r b b').symm.trans ((R.1 _).2 ((weighted_polynomial_degree (b * b')).2.1 z)))
  simp only [map_sub, map_mul] at shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq ⊢
  exact compatible_lift_of_weighted_relations (h3 (projective_filtration_family m V i)).1 (h3 (projective_filtration_family m V j)).1 (weighted_polynomial_degree b).1 (weighted_polynomial_degree b').1 (weighted_polynomial_degree u).1 (weighted_polynomial_degree u').1 (weighted_polynomial_degree (projective_filtration_family m V j ^ p)).1 (weighted_polynomial_degree (projective_filtration_family m V i ^ p)).1 shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq

end finite_scale_index.ValuationLinearAlgebra.block_matrix_data
