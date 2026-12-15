module
public import P.IntermediateFieldCondition_M54019
public import P.SpecializationComparison_M44924
public import P.ChartConditionOfMem_M64303
public import P.RationalPolynomialHomExt_M52027
public import P.DerivationEqZeroOfMemBot_M19427

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open Module MvPolynomial AbcStatement_1

namespace integer_integrality_condition_2

theorem projective_height_eq_zero_of_degree_zero (P : Pair) (hg : ∀ j, P.g j = 1 ∧ P.deg j = 0) {F : Type} [Field F] [NumberField F]
    (z : Fin (P.M + 1) → F) : P.projective_height_1 z = 0 := by
  obtain ⟨j₀, -⟩ := P.proper
  have h : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F),
      ¬ ∀ j, ∃ b, v.valuation F (aeval z (P.g j)) < v.valuation F (z b) ^ P.deg j := by
    intro v wed_100
    obtain ⟨b, hb⟩ := wed_100 j₀
    rw [(hg j₀).1, (hg j₀).2] at hb
    simp at hb
  simp [Pair.projective_height_1, h]

theorem independent_ratio_specialization_1 (h_loc_21044 : witt_lift_valuation_condition) (P : Pair) (hn : 0 < P.n) (hg : ∀ j, P.g j = 1 ∧ P.deg j = 0)
    (f : Fin (P.n + 1) → P.K) (hf : ∀ i, P.is_regular_differential 1 0 (f i))
    (hind : AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0)
    (hspec : ∃ (F' : Type) (_ : Field F') (_ : NumberField F'),
      ∀ A : Subalgebra ℚ P.K, A.FG → Nonempty (A →ₐ[ℚ] F')) : False := by
  obtain ⟨F', _, _, hF'⟩ := hspec
  obtain ⟨U, hU⟩ := h_loc_21044 P 1 f hn hf hind F' 0
  obtain ⟨φ⟩ := hF' U.A U.fg
  have h := hU φ
  rw [projective_height_eq_zero_of_degree_zero P hg] at h
  exact lt_irrefl _ h

variable {C : Type} [Field C] [CharZero C] {r N : ℕ}

def coordinate_field_of_two_families (y : Fin (r + 1) → C) (γ : Fin N → C) : IntermediateField ℚ C :=
  IntermediateField.adjoin ℚ (Set.range (Sum.elim y γ))

theorem coordinate_mem_coordinate_field (y : Fin (r + 1) → C) (γ : Fin N → C) (l : Fin (r + 1)) :
    y l ∈ coordinate_field_of_two_families y γ :=
  IntermediateField.subset_adjoin _ _ ⟨Sum.inl l, rfl⟩

theorem coeff_mem_coordinate_field (y : Fin (r + 1) → C) (γ : Fin N → C) (j : Fin N) :
    γ j ∈ coordinate_field_of_two_families y γ :=
  IntermediateField.subset_adjoin _ _ ⟨Sum.inr j, rfl⟩

open Classical in
def exists_geometric_bound_of_generators (y : Fin (r + 1) → C) (γ : Fin N → C) (symmetric_lift_of_box : Fin (N + 1) × Fin (r + 1)) : C :=
  (Fin.cons 1 γ : Fin (N + 1) → C) symmetric_lift_of_box.1 * if y symmetric_lift_of_box.2 = 0 then 1 else y symmetric_lift_of_box.2

theorem coeff_mem_of_mem_span (y : Fin (r + 1) → C) (γ : Fin N → C) (symmetric_lift_of_box : Fin (N + 1) × Fin (r + 1)) :
    exists_geometric_bound_of_generators y γ symmetric_lift_of_box ∈ coordinate_field_of_two_families y γ := by
  refine mul_mem ?_ ?_
  · refine Fin.cases ?_ (fun j => ?_) symmetric_lift_of_box.1
    · simpa using one_mem _
    · simpa using coeff_mem_coordinate_field y γ j
  · split_ifs
    · exact one_mem _
    · exact coordinate_mem_coordinate_field y γ _

theorem selected_coordinate_ne_zero_of_minor_ne_zero {y : Fin (r + 1) → C} {γ : Fin N → C} (hγ : ∀ j, γ j ≠ 0) (symmetric_lift_of_box : Fin (N + 1) × Fin (r + 1)) :
    exists_geometric_bound_of_generators y γ symmetric_lift_of_box ≠ 0 := by
  refine mul_ne_zero ?_ ?_
  · refine Fin.cases ?_ (fun j => ?_) symmetric_lift_of_box.1
    · simp
    · simpa using hγ j
  · split_ifs with h
    · exact one_ne_zero
    · exact h

def exists_weighted_enumeration (o : Fin (r + 1)) : Fin (N * (r + 1) + r + 1) ≃ Fin (N + 1) × Fin (r + 1) :=
  let e : Fin (N * (r + 1) + r + 1) ≃ Fin (N + 1) × Fin (r + 1) :=
    (finCongr (by ring)).trans finProdFinEquiv.symm
  e.trans (Equiv.swap (e 0) (0, o))

theorem weighted_enumeration_at_index (o : Fin (r + 1)) : exists_weighted_enumeration (N := N) o 0 = (0, o) := by
  simp [exists_weighted_enumeration]

theorem generator_at_normalized_coordinate {y : Fin (r + 1) → C} (γ : Fin N → C) {o : Fin (r + 1)} (hyo : y o = 1) :
    exists_geometric_bound_of_generators y γ (0, o) = 1 := by
  simp [exists_geometric_bound_of_generators, hyo]

theorem coordinate_field_eq_of_enumeration {y : Fin (r + 1) → C} (γ : Fin N → C) {o : Fin (r + 1)} (hyo : y o = 1) :
    IntermediateField.adjoin ℚ (Set.range fun i => exists_geometric_bound_of_generators y γ (exists_weighted_enumeration o i)) = coordinate_field_of_two_families y γ := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) (IntermediateField.adjoin_le_iff.2 ?_)
  · rintro _ ⟨i, rfl⟩
    exact coeff_mem_of_mem_span y γ _
  · rintro _ ⟨l | j, rfl⟩
    · by_cases hl : y l = 0
      · simp [hl]
      · refine IntermediateField.subset_adjoin _ _ ⟨(exists_weighted_enumeration o).symm (0, l), ?_⟩
        simp [exists_geometric_bound_of_generators, hl]
    · refine IntermediateField.subset_adjoin _ _ ⟨(exists_weighted_enumeration o).symm (j.succ, o), ?_⟩
      simp [exists_geometric_bound_of_generators, hyo]

theorem adjoin_coordinates_eq_top_1 {y : Fin (r + 1) → C} (γ : Fin N → C) {o : Fin (r + 1)} (hyo : y o = 1) :
    IntermediateField.adjoin ℚ (Set.range fun i =>
      (⟨exists_geometric_bound_of_generators y γ (exists_weighted_enumeration o i), coeff_mem_of_mem_span y γ _⟩ : coordinate_field_of_two_families y γ)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  have hz : (z : C) ∈ (IntermediateField.adjoin ℚ (Set.range fun i =>
      (⟨exists_geometric_bound_of_generators y γ (exists_weighted_enumeration o i), coeff_mem_of_mem_span y γ _⟩ : coordinate_field_of_two_families y γ))).map (coordinate_field_of_two_families y γ).val := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    exact (coordinate_field_eq_of_enumeration γ hyo).symm ▸ z.2
  obtain ⟨z', hz', h_loc_20426⟩ := hz
  exact (Subtype.ext h_loc_20426 : z' = z) ▸ hz'

def exi_114 (y : Fin (r + 1) → C) (γ : Fin N → C) (o : Fin (r + 1)) (hyo : y o = 1) (hγ : ∀ j, γ j ≠ 0) {n : ℕ}
    (aev_100 : Basis (Fin n) (coordinate_field_of_two_families y γ) (Derivation ℚ (coordinate_field_of_two_families y γ) (coordinate_field_of_two_families y γ))) : Pair where
  K := coordinate_field_of_two_families y γ
  M := N * (r + 1) + r
  x i := ⟨exists_geometric_bound_of_generators y γ (exists_weighted_enumeration o i), coeff_mem_of_mem_span y γ _⟩
  x_zero := Subtype.ext (by simp [weighted_enumeration_at_index, generator_at_normalized_coordinate γ hyo])
  x_ne i h := selected_coordinate_ne_zero_of_minor_ne_zero hγ _ (congrArg Subtype.val h)
  integral_comparison_eq := adjoin_coordinates_eq_top_1 γ hyo
  n := n
  aev_100 := aev_100
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def affine_chart_to_sections (y : Fin (r + 1) → C) (γ : Fin N → C) (o : Fin (r + 1)) (b : Fin (N * (r + 1) + r + 1)) :
    Subalgebra ℚ C :=
  Algebra.adjoin ℚ (Set.range fun i => exists_geometric_bound_of_generators y γ (exists_weighted_enumeration o i) / exists_geometric_bound_of_generators y γ (exists_weighted_enumeration o b))

theorem coordinate_derivation_basis_apply {y : Fin (r + 1) → C} {γ : Fin N → C} {o : Fin (r + 1)} (hyo : y o = 1)
    (hγ : ∀ j, γ j ≠ 0) {n : ℕ}
    (aev_100 : Basis (Fin n) (coordinate_field_of_two_families y γ) (Derivation ℚ (coordinate_field_of_two_families y γ) (coordinate_field_of_two_families y γ)))
    (b : Fin (N * (r + 1) + r + 1)) (z : coordinate_field_of_two_families y γ) :
    z ∈ (exi_114 y γ o hyo hγ aev_100).exists_chart_for_parameter_fiber b ↔ (z : C) ∈ affine_chart_to_sections y γ o b := by
  have is_unit_of_matrix_base_change : (Algebra.adjoin ℚ (Set.range fun i => (exi_114 y γ o hyo hγ aev_100).x i / (exi_114 y γ o hyo hγ aev_100).x b)).map
      (coordinate_field_of_two_families y γ).val = affine_chart_to_sections y γ o b := by
    refine (AlgHom.map_adjoin _ _).trans (congrArg _ (Set.ext fun w => ⟨?_, ?_⟩))
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, rfl⟩
  constructor
  · intro hz
    rw [← is_unit_of_matrix_base_change]
    exact ⟨z, hz, rfl⟩
  · intro hz
    rw [← is_unit_of_matrix_base_change] at hz
    obtain ⟨z', hz', h_loc_20426⟩ := hz
    exact (Subtype.ext h_loc_20426 : z' = z) ▸ hz'

theorem mem_adjoin_inv {t : C} (ht : IsAlgebraic ℚ t) (h0 : t ≠ 0) : t ∈ Algebra.adjoin ℚ {t⁻¹} := by
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ht.inv]
  simpa using inv_mem (IntermediateField.mem_adjoin_simple_self ℚ t⁻¹)

open Classical in
theorem generator_ratio_eq_mul (y : Fin (r + 1) → C) (γ : Fin N → C) (j j' : Fin (N + 1)) (l l' : Fin (r + 1)) :
    exists_geometric_bound_of_generators y γ (j, l) / exists_geometric_bound_of_generators y γ (j', l') =
      ((Fin.cons 1 γ : Fin (N + 1) → C) j / (Fin.cons 1 γ : Fin (N + 1) → C) j') *
        ((if y l = 0 then 1 else y l) / if y l' = 0 then 1 else y l') := by
  simp only [exists_geometric_bound_of_generators]
  ring

theorem exists_affine_chart_ratios {y : Fin (r + 1) → C} {γ : Fin N → C} {o : Fin (r + 1)} (hyo : y o = 1)
    (hγ : ∀ j, γ j ≠ 0) (h_le_6446 : ∀ j, IsAlgebraic ℚ (γ j)) (b : Fin (N * (r + 1) + r + 1)) :
    (∀ j, γ j ∈ affine_chart_to_sections y γ o b) ∧ ∃ c, y c ≠ 0 ∧ ∀ l, y l / y c ∈ affine_chart_to_sections y γ o b := by
  classical
  obtain ⟨⟨j', l'⟩, hb⟩ : ∃ p, exists_weighted_enumeration (N := N) o b = p := ⟨_, rfl⟩
  have gen : ∀ symmetric_lift_of_box, exists_geometric_bound_of_generators y γ symmetric_lift_of_box / exists_geometric_bound_of_generators y γ (j', l') ∈ affine_chart_to_sections y γ o b := fun symmetric_lift_of_box =>
    Algebra.subset_adjoin ⟨(exists_weighted_enumeration o).symm symmetric_lift_of_box, by simp [hb]⟩
  set g : Fin (N + 1) → C := Fin.cons 1 γ with hg
  have hg0 : ∀ j, g j ≠ 0 := fun j => Fin.cases (by simp [hg]) (fun j => by simpa [hg] using hγ j) j
  have hga : ∀ j, IsAlgebraic ℚ (g j) := fun j => Fin.cases (by simpa [hg] using isAlgebraic_one)
    (fun j => by simpa [hg] using h_le_6446 j) j
  have hu0 : (if y l' = 0 then (1 : C) else y l') ≠ 0 := by split_ifs with h <;> simp [h]
  have hinv : (g j')⁻¹ ∈ affine_chart_to_sections y γ o b := by
    have := gen (0, l')
    rw [generator_ratio_eq_mul, div_self hu0, mul_one] at this
    simpa [hg] using this
  have hj' : g j' ∈ affine_chart_to_sections y γ o b :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 hinv) (mem_adjoin_inv (hga j') (hg0 j'))
  have h_ne_zero_181 : ∀ j, g j ∈ affine_chart_to_sections y γ o b := by
    intro j
    have h1 := gen (j, l')
    rw [generator_ratio_eq_mul, div_self hu0, mul_one] at h1
    have := mul_mem h1 hj'
    rwa [div_mul_cancel₀ _ (hg0 j')] at this
  refine ⟨fun j => by simpa [hg] using h_ne_zero_181 j.succ, ?_⟩
  by_cases hl' : y l' = 0
  · refine ⟨o, by simp [hyo], fun l => ?_⟩
    rw [hyo, div_one]
    by_cases hl : y l = 0
    · rw [hl]; exact zero_mem _
    · have := gen (j', l)
      rw [generator_ratio_eq_mul, div_self (hg0 j'), one_mul] at this
      simpa [hl, hl'] using this
  · refine ⟨l', hl', fun l => ?_⟩
    by_cases hl : y l = 0
    · rw [hl, zero_div]; exact zero_mem _
    · have := gen (j', l)
      rw [generator_ratio_eq_mul, div_self (hg0 j'), one_mul] at this
      simpa [hl, hl'] using this

theorem aeval_mem_of_integral_coeffs {k : Type} [Field k] [Algebra k C] {σ : Type} (S : Subalgebra ℚ C)
    (hk : ∀ t : k, algebraMap k C t ∈ S) {v : σ → C} (wed_100 : ∀ l, v l ∈ S) (c : MvPolynomial σ k) : aeval v c ∈ S := by
  induction c using MvPolynomial.induction_on with
  | C a => simpa using hk a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p l hp => simpa using mul_mem hp (wed_100 l)

section Transfer
variable {E : Type} [Field E] [CharZero E] [Algebra E C]

theorem finite_derivation_apply {R A M ι : Type} [CommSemiring R] [CommSemiring A] [AddCommMonoid M] [Algebra R A]
    [Module A M] [Module R M] (s : Finset ι) (f : ι → Derivation R A M) (a : A) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

theorem exists_absolute_value_extension (K₀ : IntermediateField ℚ C) (hE : ∀ e : E, IsAlgebraic ℚ (algebraMap E C e))
    (δ : Derivation ℚ K₀ K₀) : ∃ Δ : Derivation E C C, ∀ t : K₀, Δ (t : C) = (δ t : C) := by
  obtain ⟨h_loc_24364, h₀⟩ := IntegralExtensions_2.exists_derivation_extension_of_char_zero (E := ℚ) (C := K₀) (K := C) δ
  obtain ⟨v, wed_100⟩ := IntegralExtensions_2.specialization_comparison (E := ℚ) (C := E) (K := C) h_loc_24364
    fun e => IntegralExtensions_2.derivation_zero_of_algebraic_3 h_loc_24364 (hE e)
  exact ⟨v, fun t => (wed_100 _).trans (h₀ t)⟩

theorem smooth_presentation_descent (K₀ : IntermediateField ℚ C) {m : ℕ} {t : Fin m → K₀} (ht : IsTranscendenceBasis ℚ t)
    (b' : Basis (Fin m) K₀ (Derivation ℚ K₀ K₀)) (hb' : ∀ i j, b' i (t j) = if i = j then 1 else 0)
    (u : Derivation ℚ C C) (s : K₀) : u (s : C) = ∑ i, u (t i : C) * (b' i s : C) := by
  obtain ⟨b, hb⟩ := IntegralExtensions_2.exists_coordinate_derivation_basis_1 (E := ℚ) (C := K₀) (K := C) ht
  have key : ∀ (D : Derivation ℚ K₀ C) (s : K₀), D s = ∑ i, D (t i) * b i s := by
    intro D s
    let ev : K₀ → (Derivation ℚ K₀ C →ₗ[C] C) := fun s =>
      { toFun := fun D => D s, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hrep : ∀ j, b.repr D j = D (t j) := by
      intro j
      have h := congrArg (ev (t j)) (b.sum_repr D)
      simp only [map_sum, map_smul, ev, LinearMap.coe_mk, AddHom.coe_mk, hb, smul_eq_mul] at h
      simpa using h
    have h := congrArg (ev s) (b.sum_repr D)
    simp only [map_sum, map_smul, ev, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] at h
    rw [← h]
    simp [hrep]
  have h_mem_2246 : ∀ i, ((b' i s : K₀) : C) = b i s := by
    intro i
    have := key ((Algebra.linearMap K₀ C).compDer (b' i)) s
    simp [Derivation.coe_comp, hb'] at this
    simpa using this
  have := key (u.compAlgebraMap K₀) s
  simp only [Derivation.compAlgebraMap_apply] at this
  rw [IntermediateField.algebraMap_apply] at this
  rw [this]
  simp [h_mem_2246]

theorem derivation_descent_fg (K₀ : IntermediateField ℚ C)
    (hfg : ∃ (m : ℕ) (ξ : Fin m → K₀), IntermediateField.adjoin ℚ (Set.range ξ) = ⊤)
    (hE : ∀ e : E, IsAlgebraic ℚ (algebraMap E C e)) {p m' : ℕ} (V : Fin p → Fin m' → K₀) (z : Fin m' → K₀)
    (eva_108 : ∃ D : Derivation E C C, D ≠ 0)
    (hinj : ∀ D : Derivation E C C, (fun i => ∑ l, (V i l : C) * D (z l : C)) = 0 → D = 0)
    (h_loc_21743 : ∀ D, derivation_coordinate_condition_1 (fun (D : Derivation E C C) i => ∑ l, (V i l : C) * D (z l : C)) D → D = 0) :
    (∃ D : Derivation ℚ K₀ K₀, D ≠ 0) ∧ (∀ D : Derivation ℚ K₀ K₀, (∀ i, ∑ l, V i l * D (z l) = 0) → D = 0) ∧
      ∀ D : Derivation ℚ K₀ K₀, (∀ u : Derivation ℚ K₀ K₀, ∃ s : Derivation ℚ K₀ K₀,
        ∀ i, D (∑ l, V i l * u (z l)) = ∑ l, V i l * s (z l)) → D = 0 := by
  obtain ⟨m, ξ, hξ⟩ := hfg
  obtain ⟨n, t, ht⟩ := IntegralExtensions_2.exists_fin_transcendence_basis_of_adjoin_eq_top (E := ℚ) (C := K₀) (K := K₀) hξ
  obtain ⟨b', hb'⟩ := IntegralExtensions_2.exists_coordinate_derivation_basis_1 (E := ℚ) (C := K₀) (K := K₀) ht
  have hres : ∀ (u : Derivation E C C) (s : K₀), u (s : C) = ∑ i, u (t i : C) * (b' i s : C) :=
    fun u s => smooth_presentation_descent K₀ ht b' hb' (u.restrictScalars ℚ) s
  have hW : ∀ (Δ : Derivation E C C) (δ : Derivation ℚ K₀ K₀), (∀ s : K₀, Δ (s : C) = (δ s : C)) →
      ∀ i, ∑ l, (V i l : C) * Δ (z l : C) = ((∑ l, V i l * δ (z l) : K₀) : C) := by
    intro Δ δ h i
    push_cast
    exact Finset.sum_congr rfl fun l _ => by rw [h]
  have h_le_4685 : ∀ (u : Derivation E C C) i,
      ∑ l, (V i l : C) * u (z l : C) = ∑ j, u (t j : C) * ((∑ l, V i l * b' j (z l) : K₀) : C) := by
    intro u i
    have h1 : ∀ l, (V i l : C) * u (z l : C) = ∑ j, (V i l : C) * (u (t j : C) * (b' j (z l) : C)) :=
      fun l => by rw [hres u (z l), Finset.mul_sum]
    rw [Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [IntermediateField.coe_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [IntermediateField.coe_mul]; ring
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    push_neg at h
    obtain ⟨D, hD⟩ := eva_108
    refine hD (hinj D (funext fun i => ?_))
    rw [h_le_4685]
    simp [h (b' _)]
  · intro δ hδ
    obtain ⟨Δ, hΔ⟩ := exists_absolute_value_extension K₀ hE δ
    have h0 : Δ = 0 := hinj Δ (funext fun i => by rw [hW Δ δ hΔ i, hδ i]; simp)
    ext s
    rw [← hΔ, h0]
    simp
  · intro δ hδ
    obtain ⟨Δ, hΔ⟩ := exists_absolute_value_extension K₀ hE δ
    choose S hS using fun j => hδ (b' j)
    choose B hB using fun j => exists_absolute_value_extension K₀ hE (b' j)
    choose B' hB' using fun j => exists_absolute_value_extension K₀ hE (S j)
    have h0 : Δ = 0 := by
      refine h_loc_21743 Δ fun u => ⟨∑ j, (Δ (u (t j : C)) • B j + u (t j : C) • B' j), funext fun i => ?_⟩
      show Δ (∑ l, (V i l : C) * u (z l : C)) =
        ∑ l, (V i l : C) * (∑ j, (Δ (u (t j : C)) • B j + u (t j : C) • B' j)) (z l : C)
      have hR : ∑ l, (V i l : C) * (∑ j, (Δ (u (t j : C)) • B j + u (t j : C) • B' j)) (z l : C) =
          ∑ j, (Δ (u (t j : C)) * ((∑ l, V i l * b' j (z l) : K₀) : C) +
            u (t j : C) * ((∑ l, V i l * S j (z l) : K₀) : C)) := by
        simp_rw [finite_derivation_apply, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hW _ _ (hB j) i, ← hW _ _ (hB' j) i, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hR, h_le_4685 u i, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz, hΔ, hS j i, smul_eq_mul, smul_eq_mul]
      ring
    ext s
    rw [← hΔ, h0]
    simp

end Transfer

theorem empty_index_base_change (h_loc_21044 : witt_lift_valuation_condition) {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : Homogeneous_1 ρ) (ω : HomogeneousCoefficientSystem ρ) (hΛ : ∀ b, ω.Λ b = ∅)
    {E C : Type} [Field E] [Field C] [Algebra k E] [Algebra.IsAlgebraic k E] [Algebra E C] [Algebra k C]
    [IsScalarTower k E C] {o : Fin (r + 1)} {y : Fin (r + 1) → C} (hy : ω.projective_chart_condition_1 o y) {p : ℕ}
    (lam : Fin p → Fin ω.g → E) (eva_108 : ∃ D : Derivation E C C, D ≠ 0)
    (hinj : ∀ D : Derivation E C C, (fun i => ∑ a, lam i a • ω.value_1 a o y D) = 0 → D = 0)
    (h_loc_21743 : ∀ D, derivation_coordinate_condition_1 (fun (D : Derivation E C C) i => ∑ a, lam i a • ω.value_1 a o y D) D → D = 0)
    (F : IntermediateField k E) [FiniteDimensional k F] (hd : intermediate_field_tuple_condition F y) : False := by
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI : CharZero C := charZero_of_injective_algebraMap (algebraMap E C).injective
  haveI : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.trans ℚ k E
  have hE : ∀ e : E, IsAlgebraic ℚ (algebraMap E C e) := fun e => (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
  let bilinear_operation_bound := Module.finBasis ℚ k
  let γ₀ : Fin (finrank ℚ k + p * ω.g) → E := Fin.append (fun i => algebraMap k E (bilinear_operation_bound i))
    fun t => lam (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  let h_loc_21422 : Fin (finrank ℚ k + p * ω.g) → E := fun j => if γ₀ j = 0 then 1 else γ₀ j
  let γ : Fin (finrank ℚ k + p * ω.g) → C := fun j => algebraMap E C (h_loc_21422 j)
  have hγ : ∀ j, γ j ≠ 0 := fun j => by
    simp only [γ, h_loc_21422, ne_eq, map_eq_zero_iff _ (algebraMap E C).injective]
    split_ifs with h
    · exact one_ne_zero
    · exact h
  have h_le_6446 : ∀ j, IsAlgebraic ℚ (γ j) := fun j => hE _
  have h_loc_18427 : ∀ j, algebraMap E C (γ₀ j) ∈ Algebra.adjoin ℚ (Set.range γ) := by
    intro j
    by_cases h : γ₀ j = 0
    · rw [h, map_zero]; exact zero_mem _
    · exact Algebra.subset_adjoin ⟨j, by simp [γ, h_loc_21422, h]⟩
  have homogeneous_pred : ∀ i a, algebraMap E C (lam i a) ∈ Algebra.adjoin ℚ (Set.range γ) := by
    intro i a
    have h := h_loc_18427 (Fin.natAdd _ (finProdFinEquiv (i, a)))
    simp only [γ₀, Fin.append_right, Equiv.symm_apply_apply] at h
    exact h
  have hk : ∀ t : k, algebraMap k C t ∈ Algebra.adjoin ℚ (Set.range γ) := by
    intro t
    rw [← bilinear_operation_bound.sum_repr t, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_rat_smul]
    refine Subalgebra.smul_mem _ ?_ _
    simpa [γ₀, IsScalarTower.algebraMap_apply k E C] using h_loc_18427 (Fin.castAdd _ i)
  have hyo : y o = 1 := hy.2.1
  set K₀ := coordinate_field_of_two_families y γ with hK₀
  have hGK : Algebra.adjoin ℚ (Set.range γ) ≤ K₀.toSubalgebra :=
    Algebra.adjoin_le (Set.range_subset_iff.2 fun j => coeff_mem_coordinate_field y γ j)
  have hV : ∀ i l, ∑ a, algebraMap E C (lam i a) * aeval y (ω.c a o l) ∈ K₀ := fun i l =>
    sum_mem fun a _ => mul_mem (hGK (homogeneous_pred i a))
      (aeval_mem_of_integral_coeffs K₀.toSubalgebra (fun t => hGK (hk t)) (coordinate_mem_coordinate_field y γ) _)
  let V : Fin p → Fin (r + 1) → K₀ := fun i l => ⟨_, hV i l⟩
  let z : Fin (r + 1) → K₀ := fun l => ⟨y l, coordinate_mem_coordinate_field y γ l⟩
  have h_loc_7434 : ∀ D : Derivation E C C,
      (fun i => ∑ a, lam i a • ω.value_1 a o y D) = fun i => ∑ l, (V i l : C) * D (z l : C) := by
    intro D
    funext i
    simp only [HomogeneousCoefficientSystem.value_1, Algebra.smul_def, Finset.mul_sum, V, z, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
  have hfg : ∃ (m : ℕ) (ξ : Fin m → K₀), IntermediateField.adjoin ℚ (Set.range ξ) = ⊤ :=
    ⟨_, _, adjoin_coordinates_eq_top_1 γ hyo⟩
  obtain ⟨h_ne_188, h_arg_798, h_arg_10016⟩ := derivation_descent_fg K₀ hfg hE V z eva_108
    (fun D hD => hinj D (by rw [h_loc_7434]; exact hD)) (fun D hD => h_loc_21743 D (by rw [funext h_loc_7434]; exact hD))
  have hK : (⊤ : IntermediateField ℚ K₀).FG := by
    obtain ⟨m, ξ, hξ⟩ := hfg
    exact ⟨Finset.univ.image ξ, by simpa using hξ⟩
  obtain ⟨n, aev_100, J, hn, -, hind⟩ := derivation_injectivity_criterion hK V z h_ne_188 h_arg_798 h_arg_10016
  refine independent_ratio_specialization_1 h_loc_21044 (exi_114 y γ o hyo hγ aev_100) hn (fun _ => ⟨rfl, rfl⟩)
    (fun s => (Matrix.of fun i j => ∑ l, V (J s i) l * aev_100 j (z l)).det) (fun s => ?_) hind ?_
  · refine exists_local_differential_expansion (exi_114 y γ o hyo hγ aev_100) 
      (fun (i : Fin n) (D : Derivation ℚ K₀ K₀) => ∑ l, V (J s i) l * D (z l)) fun b q i => ?_
    obtain ⟨h_loc_1431, c, hc0, hc⟩ := exists_affine_chart_ratios hyo hγ h_le_6446 b
    have hco_100 : Algebra.adjoin ℚ (Set.range γ) ≤ affine_chart_to_sections y γ o b :=
      Algebra.adjoin_le (Set.range_subset_iff.2 h_loc_1431)
    have hsK : ∀ l, y l / y c ∈ K₀ := fun l =>
      div_mem (coordinate_mem_coordinate_field y γ l) (coordinate_mem_coordinate_field y γ c)
    have h_le_7125 : ∀ l, ∑ a, algebraMap E C (lam (J s i) a) * aeval (fun j => y j / y c) (ω.c a c l) ∈
        affine_chart_to_sections y γ o b := fun l =>
      sum_mem fun a _ => mul_mem (hco_100 (homogeneous_pred _ a)) (aeval_mem_of_integral_coeffs _ (fun t => hco_100 (hk t)) hc _)
    have hRK : ∀ l, ∑ a, algebraMap E C (lam (J s i) a) * aeval (fun j => y j / y c) (ω.c a c l) ∈ K₀ :=
      fun l => sum_mem fun a _ => mul_mem (hGK (homogeneous_pred _ a)) (aeval_mem_of_integral_coeffs K₀.toSubalgebra (fun t => hGK (hk t)) hsK _)
    refine ⟨r + 1, fun l => ⟨_, hRK l⟩, fun l => ⟨_, hsK l⟩, fun l => ⟨1, ?_, ?_⟩,
      fun l => (coordinate_derivation_basis_apply hyo hγ aev_100 b ⟨_, hsK l⟩).2 (hc l), fun D => ?_⟩
    · exact (Ideal.ne_top_iff_one _).1 q.isPrime.ne_top
    · exact mul_mem (Subtype.mem _) ((coordinate_derivation_basis_apply hyo hγ aev_100 b ⟨_, hRK l⟩).2 (h_le_7125 l))
    · obtain ⟨D', rfl⟩ : ∃ D' : Derivation ℚ K₀ K₀, D' = D := ⟨D, rfl⟩
      obtain ⟨Δ, hΔ⟩ := exists_absolute_value_extension K₀ hE D'
      apply Subtype.val_injective
      have h1 := congrFun (h_loc_7434 Δ) (J s i)
      have h2 : ∀ a, ω.value_1 a o y Δ = ∑ l, aeval (fun j => y j / y c) (ω.c a c l) * Δ (y l / y c) := by
        intro a
        have := HomogeneousCoefficientSystem.value_eq_affine_derivative_sum hρ hy hc0 a (Δ.restrictScalars k)
        simpa [hΛ c, Derivation.coe_restrictScalars] using this
      show ((∑ l, V (J s i) l * D' (z l) : K₀) : C) =
        ((∑ l, (⟨_, hRK l⟩ : K₀) * D' ⟨y l / y c, hsK l⟩ : K₀) : C)
      simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, ← hΔ]
      rw [← h1]
      simp only [Algebra.smul_def, h2, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
  · refine finite_intermediate_field_base_change F y hd h_loc_21422 (coordinate_field_of_two_families y γ).val.toRingHom fun t => ?_
    obtain ⟨t, rfl⟩ : ∃ t' : K₀, t' = t := ⟨t, rfl⟩
    have ht : (t : C) ∈ IntermediateField.adjoin ℚ (Set.range (Sum.elim y γ)) := t.2
    rw [IntermediateField.mem_adjoin_iff_div] at ht
    obtain ⟨a, ha, b, hb, hab⟩ := ht
    rw [Algebra.adjoin_range_eq_range_aeval] at ha hb
    obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 ha
    obtain ⟨Q, rfl⟩ := (AlgHom.mem_range _).1 hb
    by_cases hQ : aeval (Sum.elim y γ) Q = 0
    · refine ⟨0, 1, by simp, ?_⟩
      change (t : C) * _ = _
      rw [hab, hQ]
      simp
    · exact ⟨P, Q, hQ, by change (t : C) * _ = _; rw [hab]; exact div_mul_cancel₀ _ hQ⟩

end integer_integrality_condition_2

theorem integer_integrality_condition_holds : integer_integrality_condition_2 := by
  intro h_loc_21044 k _ _ r ι ρ hρ ω hΛ E C _ _ _ _ _ _ _ o y hy p lam w eva_108 hinj h_loc_21743 F hF hd
  exact integer_integrality_condition_2.empty_index_base_change h_loc_21044 hρ ω hΛ hy lam eva_108 hinj h_loc_21743 F hd

end Corollaries_1.LogCotangent_1
