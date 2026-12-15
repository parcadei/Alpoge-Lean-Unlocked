module

public import P.SmallRangeSequence_M22798
public import P.FiltrationEstimateOfIndep_M69315
public import P.UniformizationOfPlaceBounds_M91278
public import P.SiegelUniformizationOfColoring_M33249
public import P.IntegralCoordinateLiftRelation_M04957

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {D : Type} [Fintype D] [DecidableEq D]

theorem uniform_iff_remainder_quotient {Ω M : ℕ} [NeZero Ω] [NeZero M] (X : characteristic_locus → mem_of_coordinate_extension D (Ω * M)) :
    siegel_uniformization_1 X ↔ siegel_uniformization_1 (exi_114 (fun o j => (((X o j).val : ℕ) : ZMod Ω)) (fun o j => (((X o j).val / Ω : ℕ) : ZMod M))) := by
  have hb := FiniteResidueSets.reduce_lift_pair_identity D Ω M (q := Ω * M) rfl
  constructor
  · intro hX
    exact FiniteResidueSets.uniformization_comp_bijective hX hb
  · intro h
    let e := Equiv.ofBijective _ hb
    have h2 := FiniteResidueSets.uniformization_comp_bijective h e.symm.bijective
    convert h2 using 1
    funext o
    exact (e.symm_apply_apply (X o)).symm

theorem exists_independent_siegel_lift {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (X : characteristic_locus → mem_of_coordinate_extension D q₁)
    (hX : siegel_uniformization_1 X) : ∃ (Θ : Type) (_ : Fintype Θ) (W : characteristic_locus → Θ) (f : mem_of_coordinate_extension D q₁ → Θ → mem_of_coordinate_extension D q₂),
      Indep X W ∧ siegel_uniformization_1 (fun o => f (X o) (W o)) ∧
        thi_100 (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  obtain ⟨Θ, hΘ, eva_108, f, hf⟩ := NumberFieldVolume_1.exists_lower_modulus_encoding (D := D) h
  obtain ⟨W, hW, hi⟩ := Ari_102.PrimeLocalAnalysis.exists_independent_subset_rank_bound Θ hX.1
  have h_le_2645 : siegel_uniformization_1 (exi_114 X W) := Ari_102.PrimeLocalAnalysis.uniform_pair_iff.2 ⟨hX, hW, hi.symm⟩
  obtain ⟨V, hV, h_ne_5⟩ := Ari_102.PrimeLocalAnalysis.exists_independent_subset_rank_bound Unit h_le_2645.1
  have h3 := hf X W V (Ari_102.PrimeLocalAnalysis.uniform_pair_iff.2 ⟨h_le_2645, hV, h_ne_5.symm⟩)
  exact ⟨Θ, hΘ, W, f, hi.symm, FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h3.1, h3.2⟩

theorem exists_independent_uniform_reduction {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (X : characteristic_locus → mem_of_coordinate_extension D q₂)
    (hX : siegel_uniformization_1 X) : ∃ (Θ : Type) (_ : Fintype Θ) (W : characteristic_locus → Θ) (f : mem_of_coordinate_extension D q₂ → Θ → mem_of_coordinate_extension D q₁),
      Indep X W ∧ siegel_uniformization_1 (fun o => f (X o) (W o)) ∧
        thi_100 (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  obtain ⟨Θ, hΘ, eva_108, f, hf⟩ := NumberFieldVolume_1.exists_upper_modulus_encoding (D := D) h
  obtain ⟨W, hW, hi⟩ := Ari_102.PrimeLocalAnalysis.exists_independent_subset_rank_bound Θ hX.1
  have h_le_2645 : siegel_uniformization_1 (exi_114 X W) := Ari_102.PrimeLocalAnalysis.uniform_pair_iff.2 ⟨hX, hW, hi.symm⟩
  obtain ⟨V, hV, h_ne_5⟩ := Ari_102.PrimeLocalAnalysis.exists_independent_subset_rank_bound Unit h_le_2645.1
  have h3 := hf X W V (Ari_102.PrimeLocalAnalysis.uniform_pair_iff.2 ⟨h_le_2645, hV, h_ne_5.symm⟩)
  exact ⟨Θ, hΘ, W, f, hi.symm, FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h3.1, h3.2⟩

theorem exists_siegel_extension_kernel {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : mem_of_coordinate_extension D q₁ → Θ → mem_of_coordinate_extension D q₂),
      ∀ (X : characteristic_locus → mem_of_coordinate_extension D q₁) (W : characteristic_locus → Θ) {Γ : Type} [Fintype Γ] (V : characteristic_locus → Γ), siegel_uniformization_1 (exi_114 (exi_114 X W) V) →
        siegel_uniformization_1 (exi_114 (fun o => f (X o) (W o)) V) ∧
          thi_100 (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  exact NumberFieldVolume_1.exists_lower_modulus_encoding h

theorem coordinate_residue_estimate {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : mem_of_coordinate_extension D q₂ → Θ → mem_of_coordinate_extension D q₁),
      ∀ (X : characteristic_locus → mem_of_coordinate_extension D q₂) (W : characteristic_locus → Θ) {Γ : Type} [Fintype Γ] (V : characteristic_locus → Γ), siegel_uniformization_1 (exi_114 (exi_114 X W) V) →
        siegel_uniformization_1 (exi_114 (fun o => f (X o) (W o)) V) ∧
          thi_100 (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  exact NumberFieldVolume_1.exists_upper_modulus_encoding h

theorem exists_uniform_affine_relation_bound_1 {k M : ℕ} [NeZero k] [NeZero M] (E : characteristic_locus → mem_of_coordinate_extension D k) (bounded_field_representation : characteristic_locus → mem_of_coordinate_extension D M)
    (h : siegel_uniformization_1 (exi_114 E bounded_field_representation)) :
    siegel_uniformization_1 (fun o j => (((E o j).val + k * (bounded_field_representation o j).val : ℕ) : ZMod (k * M))) ∧
      ∀ o j, (((((E o j).val + k * (bounded_field_representation o j).val : ℕ) : ZMod (k * M)).val : ℕ) : ZMod k) = E o j := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hlt : ∀ (a : ZMod k) (b : ZMod M), a.val + k * b.val < k * M := by
    intro a b
    have ha := ZMod.val_lt a
    have hb := ZMod.val_lt b
    calc a.val + k * b.val < k + k * b.val := by omega
      _ = k * (b.val + 1) := by ring
      _ ≤ k * M := Nat.mul_le_mul_left _ (by omega)
  have com_102 : ∀ (a : ZMod k) (b : ZMod M),
      (((a.val + k * b.val : ℕ) : ZMod (k * M))).val = a.val + k * b.val :=
    fun a b => ZMod.val_cast_of_lt (hlt a b)
  have hbij : Function.Bijective (fun p : mem_of_coordinate_extension D k × mem_of_coordinate_extension D M =>
      (fun j => (((p.1 j).val + k * (p.2 j).val : ℕ) : ZMod (k * M)) : mem_of_coordinate_extension D (k * M))) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun p p' hpp => ?_, ?_⟩
    · have hj : ∀ j, (p.1 j).val + k * (p.2 j).val = (p'.1 j).val + k * (p'.2 j).val := by
        intro j
        have := congrArg ZMod.val (congrFun hpp j)
        simpa only [com_102] using this
      have h1 : ∀ j, (p.1 j).val = (p'.1 j).val := by
        intro j
        have := congrArg (· % k) (hj j)
        simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
        exact this
      have h2 : ∀ j, (p.2 j).val = (p'.2 j).val := by
        intro j
        have := congrArg (· / k) (hj j)
        simp only [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at this
        exact this
      exact Prod.ext (funext fun j => ZMod.val_injective _ (h1 j))
        (funext fun j => ZMod.val_injective _ (h2 j))
    · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
  refine ⟨FiniteResidueSets.uniformization_comp_bijective h hbij, fun o j => ?_⟩
  rw [com_102, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

theorem exists_independent_uniformization {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} (Z : ∀ i, characteristic_locus → Γ i)
    (int_109 : ∀ i, Loc (Z i)) (Θ : Type) [Fintype Θ] [Nonempty Θ] :
    ∃ W : characteristic_locus → Θ, siegel_uniformization_1 W ∧ Indep (fun o i => Z i o) W := by
  obtain ⟨W, hW, hi⟩ := Ari_102.PrimeLocalAnalysis.exists_independent_subset_rank_bound Θ (Ari_102.PrimeLocalAnalysis.Loc.wei_100 int_109)
  exact ⟨W, hW, hi.symm⟩

theorem siegel_uniformization_of_coloring {Θ Γ : Type} [Fintype Θ] [DecidableEq Θ] [Fintype Γ] [DecidableEq Γ] (W : characteristic_locus → Θ)
    (hW : siegel_uniformization_1 W) (h : Θ → Γ) (hH : siegel_uniformization_1 (fun o => h (W o))) :
    ∃ (Ξ : Type) (_ : Fintype Ξ) (C : Θ → Ξ), siegel_uniformization_1 (exi_114 (fun o => h (W o)) (fun o => C (W o))) ∧
      Function.Injective (fun θ => (h θ, C θ)) := by
  exact ArithmeticIndexPositivity.siegel_uniformization_of_coloring W hW h hH

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L}

theorem uniformization_of_place_bounds {q : ℕ} [NeZero q] (X : characteristic_locus → mem_of_coordinate_extension w.D q) {Δ : Type} [Fintype Δ] (Z : characteristic_locus → Δ)
    (hXZ : siegel_uniformization_1 (exi_114 X Z)) (infinite_place_bounds_1 : Δ → 𝓞 L) {recursive_degree_bound_1 : ℕ} (hB : ∀ δ, basis_coordinate_size (w.is_transcendence_basis_sum_elim 1) (infinite_place_bounds_1 δ) ≤ recursive_degree_bound_1) :
    siegel_uniformization_1 (exi_114 (w.galois_translate 1 X (infinite_place_bounds_1 ∘ Z)) Z) ∧
      thi_100 (fun o => w.conjugate_integer_family 1 (w.galois_translate 1 X (infinite_place_bounds_1 ∘ Z)) o ≠ w.conjugate_integer_family 1 X o + infinite_place_bounds_1 (Z o)) ≤ Fintype.card w.D * recursive_degree_bound_1 / q := by
  exact NumberFieldVolume_6.uniformization_of_place_bounds X Z hXZ infinite_place_bounds_1 hB

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily
