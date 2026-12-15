import P.AnalyticAtMatrixOf_M60607
import P.ExplicitInequalities_M86570
import P.ExistsEquivariantPeriodAction_M47078
import P.ExistsUpperTriangularFactor_M33189

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting

open ComplexArithmetic.K is_dependent_over_set Module ComplexTorusAction

namespace polarized_period_relations

variable {g k N : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : ComplexTorusAction g k Γ}

theorem theta_eq_torsion_translate (b : FiniteRelationWitnesses (Fin g) N) : theta_series_summand N X.Ω b = exists_torsion_scalar_translate X.Ω N (exists_coordinate_slice_degree_lt_three b) := by
  funext a
  have e : chain_of_injective_reindexing (exists_coordinate_slice_degree_lt_three b) = field_range_le_of_ratios_generate b := by ext <;> simp [chain_of_injective_reindexing, exists_coordinate_slice_degree_lt_three, field_range_le_of_ratios_generate]
  rw [theta_series_summand, generic_point_eq_orbit_eval X.exi_130, exists_torsion_scalar_translate, e]

theorem torsion_slice_mem_lattice (N₀ : N ≠ 0) (b : FiniteRelationWitnesses (Fin g) N) : subgroup_level_condition X.lattice N (exists_coordinate_slice_degree_lt_three b) := fun l hl => by
  obtain ⟨z, hz⟩ := PolynomialSystems.auxiliary_substitution_mem (PolynomialSystems.smul_coordinate_mem N₀ b) (X.le hl)
  exact ⟨z, by
    rw [← hz, auxiliary_polynomial_substitution_1, auxiliary_polynomial_substitution_1, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_dotProduct, ← smul_sub, nsmul_eq_mul]⟩

theorem theta_summand_periodic (N₀ : N ≠ 0) (hN : Even N) (b : FiniteRelationWitnesses (Fin g) N) :
    period_function_condition_1 X.Ω X.lattice (N ^ 2) (theta_series_summand N X.Ω b) :=
  theta_eq_torsion_translate b ▸ period_condition_torsion_translate hN (torsion_slice_mem_lattice N₀ b)

theorem exists_nonzero_relation_of_card_lt (X : ComplexTorusAction g k Γ) {n : ℕ} (n₀ : n ≠ 0) :
    ∃ H : Subgroup Γ, H.index ≠ 0 ∧ H.index ≤ ((n * k) ^ (2 * g)).factorial ∧
      ∀ σ ∈ H, ∀ y, n • y = 0 → X.action σ y = y := by
  let T := {y : auxiliary_index_type (Fin g) ⧸ X.lattice | n • y = 0}
  have : Finite T := Set.finite_of_encard_le_coe (X.torsion_encard_le n₀)
  have card : Nat.card T ≤ (n * k) ^ (2 * g) := by
    have := X.torsion_encard_le n₀
    rw [← Set.Finite.cast_ncard_eq ‹Finite T›] at this
    exact_mod_cast this
  let : MulAction Γ T :=
    { smul σ y := ⟨X.action σ y.1, (map_nsmul _ _ _).symm.trans (by rw [y.2, map_zero])⟩
      one_smul y := Subtype.ext congr($(map_one X.action) y.1)
      mul_smul σ τ y := Subtype.ext congr($(map_mul X.action σ τ) y.1) }
  refine ⟨(MulAction.toPermHom Γ T).ker, ?_, ?_, fun σ h y hy => congr(($h ⟨y, hy⟩).1)⟩
  · rw [Subgroup.index_ker]
    exact Nat.card_pos.ne'
  · rw [Subgroup.index_ker]
    exact (Subgroup.card_le_card_group _).trans (Nat.card_perm.trans_le (Nat.factorial_le card))

theorem normal_core_index_dvd_factorial {G : Type*} [Group G] (H : Subgroup G) (h : H.index ≠ 0) :
    H.normalCore.index ∣ H.index.factorial := by
  have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero h
  rw [Subgroup.normalCore_eq_ker, Subgroup.index_ker, Subgroup.index_eq_card, ← Nat.card_perm]
  exact Subgroup.card_subgroup_dvd_card _

end polarized_period_relations

open polarized_period_relations in
theorem complex_subfield : polarized_period_relations := by
  unfold polarized_period_relations torus_action_principle
  intro g k Γ X N N₀ hN
  have k₀ := X.ne_zero
  obtain ⟨H, H₀, H₁, fix⟩ := exists_nonzero_relation_of_card_lt X (n := 2 * (N ^ 2 * k ^ 2) ^ 2) (by positivity)
  have the_104 : ∀ σ ∈ H, ∃ c : ℂ, c ≠ 0 ∧
      ∀ b, galois_period_compatibility σ.1 (X.action σ) (theta_series_summand N X.Ω b) (c • theta_series_summand N X.Ω b) := fun σ hσ => by
    obtain ⟨c, c₀, hc⟩ := even_torsion_translate_relation (σ := σ) N₀ hN (fix σ hσ)
    exact ⟨c, c₀, fun b => by rw [theta_eq_torsion_translate]; exact hc _ (torsion_slice_mem_lattice N₀ b)⟩
  have ne : ∀ a, ∃ b, theta_series_summand N X.Ω b a ≠ 0 := fun a => by
    by_contra! h
    exact normalized_point_ne_zero X.exi_130 hN N₀ ((N : ℝ) • a) (funext h)
  refine ⟨⟨N₀, hN, theta_summand_periodic N₀ hN, H, H₀, the_104⟩, ne, fun d Γ₀ hd => ?_⟩
  have i₀ : (H.map Γ.subtype).index ≠ 0 := by
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero H₀ Γ₀
  have dvd := normal_core_index_dvd_factorial _ i₀
  have c₀ : (H.map Γ.subtype).normalCore.index ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.factorial_ne_zero _) dvd
  have c₁ : (H.map Γ.subtype).normalCore.index ≤ (d * integral_degree_bound_7 g k N).factorial := by
    refine (Nat.le_of_dvd (Nat.factorial_pos _) dvd).trans (Nat.factorial_le ?_)
    rw [Subgroup.index_map_subtype, mul_comm]
    exact Nat.mul_le_mul hd H₁
  obtain ⟨L, _, _, -, i, inst_normalized_inverse_data_linear, mem, -⟩ := exists_field_of_fixed_elements _ c₀
  refine ⟨L, _, ‹_›, i, inst_normalized_inverse_data_linear.trans c₁, fun a ha => ?_⟩
  obtain ⟨b₀, h₀⟩ := ne a
  have fixed (b) : ∀ τ ∈ (H.map Γ.subtype).normalCore,
      τ (theta_series_summand N X.Ω b a / theta_series_summand N X.Ω b₀ a) = theta_series_summand N X.Ω b a / theta_series_summand N X.Ω b₀ a := by
    intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := Subgroup.mem_map.1 (Subgroup.normalCore_le _ hτ)
    obtain ⟨c, c₀, hc⟩ := the_104 σ hσ
    obtain ⟨κ, infinite_place_bounds_1, hκ⟩ := ha σ N N₀ hN
    have e (b') : σ.1 (theta_series_summand N X.Ω b' a) = κ * (c • theta_series_summand N X.Ω b') a :=
      hκ _ _ (theta_summand_periodic N₀ hN b')
        ((theta_function_space X.Ω X.lattice (N ^ 2)).smul_mem c (theta_summand_periodic N₀ hN b')) (hc b')
    rw [Subgroup.coe_subtype, map_div₀, e, e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ infinite_place_bounds_1, mul_div_mul_left _ _ c₀]
  choose y hy using fun b => mem _ (fixed b)
  refine ⟨y, theta_series_summand N X.Ω b₀ a, h₀, funext fun b => ?_⟩
  rw [Pi.smul_apply, Function.comp_apply, hy, smul_eq_mul]
  field_simp

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting
