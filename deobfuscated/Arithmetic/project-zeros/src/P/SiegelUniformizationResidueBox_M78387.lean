module
public import P.UniformizationResidueTransform_M03594
import P.ExistsUniformTraceBound_M30734

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

section Box

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' bounded_range_condition : σ → ℕ)

def complex_region (k : σ × Fin N) : ℕ := if k.1 ∈ ch then q' k.1 else q k.1

variable [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (bounded_range_condition α)]

instance complex_region_ne_zero (k : σ × Fin N) : NeZero (complex_region N ch q q' k) :=
  ⟨by unfold complex_region; split_ifs <;> exact NeZero.ne _⟩

def assemble_residue_box (b : ∀ k : σ × Fin N, ZMod (complex_region N ch q q' k)) : measure_coordinate N ch q q' :=
  (fun k => ((b k.1).val : ZMod (q' k.1.1)), fun k => ((b k.1).val : ZMod (q k.1.1)))

omit [∀ α, NeZero (bounded_range_condition α)] in
theorem assemble_residue_box_injective : Function.Injective (assemble_residue_box N ch q q') := by
  intro b b' h_ne_zero_1195
  funext k
  apply ZMod.val_injective
  by_cases h : k.1 ∈ ch
  · have h1 := congrArg (fun x : measure_coordinate N ch q q' => (x.1 ⟨k, h⟩).val) h_ne_zero_1195
    simp only [assemble_residue_box, ZMod.val_natCast] at h1
    have hq : complex_region N ch q q' k = q' k.1 := by simp [complex_region, h]
    rwa [Nat.mod_eq_of_lt ((ZMod.val_lt (b k)).trans_eq hq),
      Nat.mod_eq_of_lt ((ZMod.val_lt (b' k)).trans_eq hq)] at h1
  · have h1 := congrArg (fun x : measure_coordinate N ch q q' => (x.2 ⟨k, h⟩).val) h_ne_zero_1195
    simp only [assemble_residue_box, ZMod.val_natCast] at h1
    have hq : complex_region N ch q q' k = q k.1 := by simp [complex_region, h]
    rwa [Nat.mod_eq_of_lt ((ZMod.val_lt (b k)).trans_eq hq),
      Nat.mod_eq_of_lt ((ZMod.val_lt (b' k)).trans_eq hq)] at h1

theorem card_complex_region :
    Fintype.card (∀ k : σ × Fin N, ZMod (complex_region N ch q q' k)) = Fintype.card (measure_coordinate N ch q q') := by
  simp only [Fintype.card_pi, Fintype.card_prod, ZMod.card]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun k : σ × Fin N => k.1 ∈ ch)]
  congr 1
  · exact Finset.prod_congr rfl fun k _ => by simp [complex_region, k.2]
  · exact Finset.prod_congr rfl fun k _ => by simp [complex_region, k.2]

theorem assemble_residue_box_bijective : Function.Bijective (assemble_residue_box N ch q q') :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨assemble_residue_box_injective N ch q q', card_complex_region N ch q q'⟩

theorem siegel_uniformization_residue_box (Z : characteristic_locus → ∀ k : σ × Fin N, ZMod (complex_region N ch q q' k)) (int_109 : siegel_uniformization_1 Z) :
    siegel_uniformization_1 fun o => assemble_residue_box N ch q q' (Z o) :=
  PrimeIndexedMeasures.uniform_comp_bijective int_109 (assemble_residue_box_bijective N ch q q')

def lift_residue_family {w : FlatUltrafilterModel} (y : Inv_100 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) :
    Inv_100 w (∀ k : σ × Fin N, ZMod (complex_region N ch q q' k)) :=
  (lift_invariant_family N ch q q' bounded_range_condition y ρ).exi_108 (assemble_residue_box N ch q q') (siegel_uniformization_residue_box N ch q q')

theorem uniform_trace_estimate_2 {w : FlatUltrafilterModel} (y : Inv_100 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0)
    (C : characteristic_locus → prime_measure_space_1 N ch q bounded_range_condition) (Z : characteristic_locus → ∀ k : σ × Fin N, ZMod (complex_region N ch q q' k)) (h : siegel_uniformization_1 (exi_114 C Z)) :
    (lift_residue_family N ch q q' bounded_range_condition y ρ).Y Z =
      filtration_level_condition_bounded_filtration_map Z (y.Y (fun o => lift_residue_coordinates N ch q q' bounded_range_condition (C o, assemble_residue_box N ch q q' (Z o))) ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction C) := by
  have hK : siegel_uniformization_1 (exi_114 C fun o => assemble_residue_box N ch q q' (Z o)) :=
    PrimeIndexedMeasures.uniform_comp_bijective h (Function.bijective_id.prodMap (assemble_residue_box_bijective N ch q q'))
  show (lift_invariant_family N ch q q' bounded_range_condition y ρ).Y (fun o => assemble_residue_box N ch q q' (Z o)) = _
  rw [lift_invariant_family, Inv_100.proj_coordinate_eq _ C _ hK,
    filtration_map_eq_of_mutual_observability (Z := fun o => assemble_residue_box N ch q q' (Z o)) (Z' := Z) (fun ω ω' e => by simp only [e])
      (fun ω ω' e => assemble_residue_box_injective N ch q q' e)]
  rfl

end Box

theorem exists_uniform_residue_constant (hH : galois_field_measure_condition) : ∃ c : ℕ, ∀ (w : FlatUltrafilterModel), masked_coefficient_condition_1 w.A →
    ∀ (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (S z : ℝ), AdjointInvariantProjector c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α)) (M : σ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.InvariantPairApproximation sc Q (a α))) →
    ∀ (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
      (∀ α ∈ ch, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' α) → (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (ζ' : ∀ α, α ∈ ch → ResidueCellEstimate w sc (q' α) (a α)),
      (∀ α (h : α ∈ ch) (X : characteristic_locus → ZMod (q' α)), siegel_uniformization_1 X →
        |isi_100 ((ζ' α h).Y X) ^ 2 - profile_comparison sc.n (a α) (a α)| ≤ 1 / sc.T) →
    ∀ (y : Inv_100 w (∀ k : σ × Fin N, ZMod (q k.1))) (R D o ε : ℝ),
      (∀ X : characteristic_locus → ∀ k : σ × Fin N, ZMod (q k.1), siegel_uniformization_1 X → w.WeightedFiberEstimate (y.Y X) R D o ∧
        dist (y.Y X) (w.invariant_pair_value N J fun k ω => X ω k) ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) →
      1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ → 0 ≤ ε → ε ≤ 1 →
    ∃ (bounded_range_condition : σ → ℕ) (_ : ∀ α, NeZero (bounded_range_condition α)),
      (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (bounded_range_condition α) P) ∧
      (∀ α ∈ ch, (bounded_range_condition α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) ∧
      (∀ α ∈ ch, Real.log (q α) - Real.log (q' α) - (2 * c + 1) * Real.log (g.β * sc.T) ≤ Real.log (bounded_range_condition α)) ∧
      ∀ Z : characteristic_locus → (∀ k : σ × Fin N, ZMod (complex_region N ch q q' k)), siegel_uniformization_1 Z →
        dist ((lift_residue_family N ch q q' bounded_range_condition y (S ^ 10).toNNReal).Y Z)
            (((Inv_100.box (Inv_100.wei_100 fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toInv_100)
              (Inv_100.wei_100 fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toInv_100)).exi_108
              (assemble_residue_box N ch q q') (siegel_uniformization_residue_box N ch q q')).Y Z) ≤
          (ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) ∧
        w.WeightedFiberEstimate ((lift_residue_family N ch q q' bounded_range_condition y (S ^ 10).toNNReal).Y Z)
          (2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T)
          (D - N * ∑ α ∈ ch, family_mass sc.n (a α) *
              (Real.log (q α) - Real.log (q' α) - (2 * c + 1) * Real.log (g.β * sc.T)) +
            ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z))
          (o + 2 / sc.T) := by
  obtain ⟨c, hc⟩ := exists_masked_projector_exponent hH
  refine ⟨c, fun w hw sc g S z hM σ _ _ N a q Ω _ hF J M hM₁ hM₂ h_loc_4806 ch q' _ hq₁ hq₂ ζ' hζ y R D o ε hy
    hR₁ hR₂ h_le_6526 h_loc_679 ho₁ ho₂ hε₁ hε₂ => ?_⟩
  obtain ⟨bounded_range_condition, h_le_7275, h₁, h₂, h₃, h₄⟩ := hc w hw sc g S z hM σ N a q Ω hF J M hM₁ hM₂ h_loc_4806 ch q' hq₁ hq₂ ζ' hζ y R D
    o ε hy hR₁ hR₂ h_le_6526 h_loc_679 ho₁ ho₂ hε₁ hε₂
  exact ⟨bounded_range_condition, h_le_7275, h₁, h₂, h₃, fun Z int_109 => h₄ _ (siegel_uniformization_residue_box N ch q q' Z int_109)⟩

end ExtendedRiemannHypothesis_1
