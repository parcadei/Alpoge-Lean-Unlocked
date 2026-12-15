import P.ExplicitInequalities_M86570
import P.AnalyticAtMatrixOf_M60607
import P.FormTransformSelf_M82381
import P.SubmoduleGroupProperty_M32229

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting

open ComplexArithmetic.K is_dependent_over_set Matrix

namespace lattice_span_and_projective_evaluation

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : ComplexTorusAction g k Γ)

def lattice_coordinate_hom (g : ℕ) : ((Fin g → ℤ) × (Fin g → ℤ)) →+ auxiliary_index_type (Fin g) :=
  .mk' lattice_pair_index_1 fun a b => by ext <;> simp [lattice_pair_index_1]

def period_subgroup_1 : AddSubgroup ((Fin g → ℤ) × (Fin g → ℤ)) := X.lattice.comap (lattice_coordinate_hom g)

theorem smul_mem_period_subgroup (l : (Fin g → ℤ) × (Fin g → ℤ)) : k • l ∈ period_subgroup_1 X := by
  show lattice_pair_index_1 (k • l) ∈ X.lattice
  have e : lattice_pair_index_1 (k • l) = k • lattice_pair_index_1 l := by ext <;> simp [lattice_pair_index_1]
  rw [e]
  exact X.exponent _ (lattice_pair_index_mem l)

noncomputable def exists_ring_model_of_galois_rat_func : SeparatingFormFamily g k (V (Fin g) ⧸ (period_subgroup_1 X).map (period_lattice_hom g)) ⊥ :=
  quotient_invariant_family X.exi_130 X.ne_zero (smul_mem_period_subgroup X)

theorem map_eq_zero_iff_mem_period {a : V (Fin g)} : (exists_ring_model_of_galois_rat_func X).map a = 0 ↔ a ∈ X.period_subgroup_locus := by
  show (QuotientAddGroup.mk' _ a : V (Fin g) ⧸ (period_subgroup_1 X).map (period_lattice_hom g)) = 0 ↔ _
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, ComplexTorusAction.mem_period_lattice_iff]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨_, hl, reindex_lattice_embedding l⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨l, rfl⟩ := mem_lattice_range_iff.1 (X.le hb)
    exact ⟨l, hb, (reindex_lattice_embedding l).symm⟩

theorem compose_nat_smul_eq_real_smul (G : V (Fin g) → ℂ) : (fun x : V (Fin g) => G (16 • x)) = fun x => G (((16 : ℕ) : ℝ) • x) :=
  funext fun x => by rw [Nat.cast_smul_eq_nsmul]

theorem period_condition_of_scaled_theta {G : V (Fin g) → ℂ} (h : (exists_ring_model_of_galois_rat_func X).LatticeThetaFunction G) :
    period_function_condition_1 X.Ω X.lattice (16 ^ 2) fun x => G (16 • x) := by
  rw [compose_nat_smul_eq_real_smul]
  refine ⟨?_, fun l hl => ?_⟩
  · have e := differentiable_germ_smul h.1 ((16 : ℕ) : ℝ)
    rwa [mul_one, ← Nat.cast_pow] at e
  · rw [height_chain_smul, reindex_nsmul_1, Nat.cast_smul_eq_nsmul, h.2 (chain_of_injective_reindexing l) ((map_eq_zero_iff_mem_period X).2 (ComplexTorusAction.mem_period_lattice_iff.2 ⟨l, hl, rfl⟩))]

theorem exists_valuation_parameter_2 {F : V (Fin g) → ℂ} (hF : F ∈ theta_function_space X.Ω X.lattice (16 ^ 2)) :
    ∃ G, (exists_ring_model_of_galois_rat_func X).LatticeThetaFunction G ∧ F = fun x => G (16 • x) := by
  have hF' : period_function_condition_1 X.Ω X.lattice (16 ^ 2) F := hF
  obtain ⟨G, hG, rfl⟩ := exists_unit_scale_germ (r := 16) (by norm_num) hF'.1
  refine ⟨G, ⟨hG, fun l hl => ?_⟩, (compose_nat_smul_eq_real_smul G).symm⟩
  obtain ⟨b, hb, rfl⟩ := (map_eq_zero_iff_mem_period X).1 hl
  have e := hF'.2 b hb
  rw [height_chain_smul] at e
  have e' := eq_of_precomp_smul_eq (by norm_num) e
  rwa [reindex_nsmul_1, Nat.cast_smul_eq_nsmul] at e'

end lattice_span_and_projective_evaluation

theorem prime_ideal_condition_holds_2 : lattice_span_and_projective_evaluation := by
  intro g k Γ X
  classical
  let Y := lattice_span_and_projective_evaluation.exists_ring_model_of_galois_rat_func X
  let e := Fintype.equivFin (FiniteRelationWitnesses (Fin g) (16 * k))
  let h_loc_12414 : Fin (Fintype.card (FiniteRelationWitnesses (Fin g) (16 * k))) → V (Fin g) → ℂ := fun i => Y.base_estimate_of_norm_transform (e.symm i)
  have sub : Set.range Y.base_estimate_of_norm_transform ⊆ Set.range h_loc_12414 := by
    rintro _ ⟨b, rfl⟩
    exact ⟨e b, by simp [h_loc_12414]⟩
  have sys : Y.TranslationInvariantForms h_loc_12414 := ⟨fun i => SeparatingFormFamily.base_estimate_is_theta_function (X := Y) _,
    fun σ i => (SeparatingFormFamily.base_estimate_is_theta_function (X := Y) _).form_transform_self σ, fun b => Submodule.subset_span (sub ⟨b, rfl⟩)⟩
  obtain ⟨f, Λ, M⟩ := sys.exists_integral_projective_family
  refine ⟨_, fun i a => h_loc_12414 i (16 • a), f, Λ, le_antisymm ?_ fun F hF => ?_, M.embeds,
    fun a => (M.mem_iff a).trans (lattice_span_and_projective_evaluation.map_eq_zero_iff_mem_period X), fun a => ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact lattice_span_and_projective_evaluation.period_condition_of_scaled_theta X (SeparatingFormFamily.base_estimate_is_theta_function (X := Y) _)
  · obtain ⟨G, hG, rfl⟩ := lattice_span_and_projective_evaluation.exists_valuation_parameter_2 X hF
    have m := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ ℂ fun x : V (Fin g) => 16 • x)
      (Submodule.span_mono sub (submodule_group_property _ _ _ _ Y G hG))
    rwa [Submodule.map_span, ← Set.range_comp] at m
  · obtain ⟨c, c₀, hc⟩ := M.value a
    exact ⟨c⁻¹, inv_ne_zero c₀, by rw [show f (eve_101 X.Ω a) = _ from hc, inv_smul_smul₀ c₀]⟩

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting
