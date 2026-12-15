module
public import P.ExistsAnalyticInverseAdd_M62924

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.ArithmeticValuations.local_valuation_of_absolute_value_extension
open AlgebraicGeometry CategoryTheory w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness ProperIntegralVariety

variable {k : Type} [Field k] {V : ProperIntegralVariety k}

private theorem formal_relation_of_section_germ {U : V.X.Opens} [Nonempty U] {y : V.X} (hy : y ∈ U) (s : Γ(V.X, U)) :
    formal_series_relation y (V.X.germToFunctionField U s) :=
  ⟨V.X.presheaf.germ U y hy s, Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hy s⟩

private theorem mem_basic_open_of_unit_germ {U : V.X.Opens} [Nonempty U] {y : V.X} (hy : y ∈ U) (s : Γ(V.X, U))
    (h : is_unit_at y (V.X.germToFunctionField U s)) : y ∈ V.X.basicOpen s := by
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hy s] at h
  exact (V.X.mem_basicOpen s y hy).2 (unit_at_iff_stalk_unit.1 h)

private theorem germ_to_function_field_restrict {U U' : V.X.Opens} [Nonempty U] [Nonempty U'] (i : U' ≤ U) (s : Γ(V.X, U)) :
    V.X.germToFunctionField U' (V.X.presheaf.map (homOfLE i).op s) = V.X.germToFunctionField U s :=
  TopCat.Presheaf.germ_res_apply _ _ _ _ s

private theorem exists_uniform_denominator_power {U : V.X.Opens} (hU : IsAffineOpen U) [Nonempty U] (s : Γ(V.X, U))
    [Nonempty (V.X.basicOpen s)] (f : V.K) (hf : ∀ y ∈ V.X.basicOpen s, formal_series_relation y f) :
    ∃ e : ℕ, ∀ y ∈ U, formal_series_relation y (V.X.germToFunctionField U s ^ e * f) := by
  obtain ⟨t, rfl⟩ := (mem_germ_range_iff (hU.basicOpen s) f).2 hf
  have := hU.isLocalization_basicOpen s
  obtain ⟨e, a, ha⟩ := IsLocalization.Away.surj s t
  have h := congrArg (V.X.germToFunctionField (V.X.basicOpen s)) ha
  simp only [map_mul, map_pow, RingHom.algebraMap_toAlgebra] at h
  rw [germ_to_function_field_restrict, germ_to_function_field_restrict] at h
  refine ⟨e, fun y hy => ?_⟩
  rw [mul_comm, h]
  exact formal_relation_of_section_germ hy a

theorem exists_local_series_data (U : V.X.affineOpens) (W : V.X → V.X.Opens) (eva_108 : ∃ x, x ∈ U.1)
    (hW : ∀ x ∈ U.1, x ∈ W x) : ∃ (n : ℕ) (x : Fin n → V.X) (g c : Fin n → V.K), (∀ a, x a ∈ U.1) ∧
      (∀ a, ∀ y ∈ U.1, formal_series_relation y (g a) ∧ formal_series_relation y (c a) ∧ (is_unit_at y (g a) → y ∈ W (x a))) ∧
      ∑ a, c a * g a = 1 ∧ ∀ a f, (∀ y ∈ U.1, y ∈ W (x a) → formal_series_relation y f) →
        ∃ e : ℕ, ∀ y ∈ U.1, formal_series_relation y (g a ^ e * f) := by
  obtain ⟨x₀, hx₀⟩ := eva_108
  have hU := U.2
  have : Nonempty U.1 := ⟨⟨x₀, hx₀⟩⟩
  have hex : ∀ x : U.1, ∃ s : Γ(V.X, U.1), V.X.basicOpen s ≤ W x ∧ (x : V.X) ∈ V.X.basicOpen s :=
    fun x => hU.exists_basicOpen_le (V := W x) ⟨x, hW x x.2⟩ x.2
  choose σ h_loc_12284 h_loc_12867 using hex
  have hlo_136 : Ideal.span (Set.range σ) = ⊤ := by
    rw [← hU.self_le_iSup_basicOpen_iff]
    intro y hy
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨σ ⟨y, hy⟩, ⟨y, hy⟩, rfl⟩, h_loc_12867 ⟨y, hy⟩⟩
  obtain ⟨n, c, s, hcs⟩ := Submodule.mem_span_set'.1
    (hlo_136 ▸ Submodule.mem_top : (1 : Γ(V.X, U.1)) ∈ Ideal.span (Set.range σ))
  choose p hp using fun a => (s a).2
  refine ⟨n, fun a => (p a : V.X), fun a => V.X.germToFunctionField U.1 (σ (p a)),
    fun a => V.X.germToFunctionField U.1 (c a), fun a => (p a).2,
    fun a y hy => ⟨formal_relation_of_section_germ hy _, formal_relation_of_section_germ hy _,
      fun hu => h_loc_12284 _ (mem_basic_open_of_unit_germ hy _ hu)⟩, ?_, fun a f hf => ?_⟩
  · have h := congrArg (V.X.germToFunctionField U.1) hcs
    simpa [map_sum, hp, smul_eq_mul] using h
  · have : Nonempty (V.X.basicOpen (σ (p a))) := ⟨⟨_, h_loc_12867 (p a)⟩⟩
    exact exists_uniform_denominator_power hU _ f fun y hy => hf y (V.X.basicOpen_le _ hy) (h_loc_12284 _ hy)

theorem exists_open_series_neighborhood {ι : Type} [Finite ι] {x : V.X} (f : ι → V.K)
    (hf : ∀ i, formal_series_relation x (f i)) : ∃ O : V.X.Opens, x ∈ O ∧ ∀ y ∈ O, ∀ i, formal_series_relation y (f i) := by
  choose O h_loc_13692 hO using fun i => exists_generic_open_formal_series_relation (hf i)
  refine ⟨⟨⋂ i, (O i : Set V.X), isOpen_iInter_of_finite fun i => (O i).2⟩, Set.mem_iInter.2 h_loc_13692,
    fun y hy i => hO i y (Set.mem_iInter.1 hy i)⟩

end w_arith.MonotoneChainCompleteness.ArithmeticValuations.local_valuation_of_absolute_value_extension
