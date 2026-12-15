module
public import P.BoxGluingCoordinate_M27275
public import P.PairingResidueWeights_M05742
public import P.SubmodulePreorder_M44948
public import P.MapFieldElement_M13273

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDistribution_8
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3 ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime]

namespace PrimeMeasureIdentities

variable {m : ℕ} {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ}

theorem congruent_up_to_unit_congr {ι : Type} {x x' y y' : ℕ → ι → Ω.F} (h : con_103 p x y) (hx : ∀ D i, x D i = x' D i)
    (hy : ∀ D i, y D i = y' D i) : con_103 p x' y' :=
  ((con_103.ideal_morphism_transport fun D i => (hx D i).symm).trans h).trans (con_103.ideal_morphism_transport hy)

theorem signed_level_const_of_unit {N : Sig_100 Ω} {y : Ω.F} (h : signed_level_condition N p fun _ (_ : Unit) => y) (ι : Type) :
    signed_level_condition N p fun _ (_ : ι) => y := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.mono fun D hD _ => hD ()⟩

theorem torus_elements_commute (X : EquivariantPrimeFamily m Ω κ) (k k' : ℕ →₀ ℤ) (D : ℕ) (s t : (padic_matrix_set_transform p)ˣ) :
    Commute ((X.sq_box_card_le_pow k).tor p D s) ((X.sq_box_card_le_pow k').tor p D t) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, Sig_100.tor_fst, Sig_100.tor_fst]
  exact ((X.finite_family_matrix_compatible k' k _) _).symm.eq

theorem torus_action_up_to_unit (X : EquivariantPrimeFamily m Ω κ) {ι : Type} {y : Ω.F} (h : signed_level_condition (X.sq_box_card_le_pow 0) p fun _ (_ : ι) => y)
    (t : ι → (padic_matrix_set_transform p)ˣ) : con_103 p (fun D i => unit_action_hom ((X.sq_box_card_le_pow 0).tor p D (t i)) • y) fun _ _ => y := by
  have ha := EquivariantPrimeFamily.torsion_unit_action_mul h h t
  have hn := inverse_torus_action_congruent_up_to_unit X h t
  simp only [add_zero, neg_zero] at ha hn
  have hs := hn.smul fun D i => unit_action_hom ((X.sq_box_card_le_pow 0).tor p D (t i))
  refine ha.trans (congruent_up_to_unit_congr hs.symm ?_ ?_)
  · intro D i
    rw [map_mul, mul_smul]
  · intro D i
    simp

theorem signed_level_torsion_smul (X : EquivariantPrimeFamily m Ω κ) {ι : Type} {y : Ω.F} (hy : ∀ k, signed_level_condition (X.sq_box_card_le_pow k) p fun _ (_ : ι) => y)
    (t : ι → (padic_matrix_set_transform p)ˣ) (k : ℕ →₀ ℤ) (n : ℕ) :
    con_103 p (fun D i => unit_action_hom ((X.sq_box_card_le_pow (n • k)).tor p D (t i)) • y)
      fun D i => unit_action_hom ((X.sq_box_card_le_pow k).tor p D (t i) ^ n) • y := by
  induction n with
  | zero => simpa using torus_action_up_to_unit X (hy 0) t
  | succ n ih =>
    rw [show (n + 1) • k = k + n • k by rw [add_nsmul, one_nsmul, add_comm]]
    have ha := EquivariantPrimeFamily.torsion_unit_action_mul (hy k) (hy (n • k)) t
    have hs := ih.smul fun D i => unit_action_hom ((X.sq_box_card_le_pow k).tor p D (t i))
    refine ha.trans (congruent_up_to_unit_congr hs ?_ ?_)
    · intro D i
      rw [map_mul, mul_smul]
    · intro D i
      rw [pow_succ', map_mul, mul_smul]

theorem signed_level_sum_single (X : EquivariantPrimeFamily m Ω κ) {ι : Type} {y : Ω.F} (hy : ∀ k, signed_level_condition (X.sq_box_card_le_pow k) p fun _ (_ : ι) => y)
    (t : ι → (padic_matrix_set_transform p)ˣ) (j : ℕ) :
    con_103 p (fun D i => unit_action_hom ((X.sq_box_card_le_pow (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i)) • y)
      fun D i => unit_action_hom (torsion_unit_product (fun l => X.padic_value_prime_zpow l) p D (t i) j) • y := by
  induction j with
  | zero => simpa [torsion_unit_product] using torus_action_up_to_unit X (hy 0) t
  | succ j ih =>
    have hW : ∑ l ∈ Finset.range (j + 1), Finsupp.single l (l : ℤ) =
        j • Finsupp.single j (1 : ℤ) + ∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ) := by
      rw [Finset.sum_range_succ, add_comm, Finsupp.smul_single, nsmul_eq_mul, mul_one]
    have hnl : X.padic_value_prime_zpow j = X.sq_box_card_le_pow (Finsupp.single j 1) := rfl
    rw [hW]
    simp only [torsion_unit_product, hnl]
    have ha := EquivariantPrimeFamily.torsion_unit_action_mul (hy (j • Finsupp.single j (1 : ℤ)))
      (hy (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))) t
    have hn := (signed_level_torsion_smul X hy t (Finsupp.single j 1) j).smul fun D i =>
      unit_action_hom ((X.sq_box_card_le_pow (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i))
    have hi := ih.smul fun D i => unit_action_hom ((X.sq_box_card_le_pow (Finsupp.single j 1)).tor p D (t i) ^ j)
    have e1 : con_103 p (fun D i => unit_action_hom ((X.sq_box_card_le_pow (j • Finsupp.single j (1 : ℤ))).tor p D (t i) *
          (X.sq_box_card_le_pow (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i)) • y)
        fun D i => unit_action_hom ((X.sq_box_card_le_pow (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i)) •
          unit_action_hom ((X.sq_box_card_le_pow (Finsupp.single j 1)).tor p D (t i) ^ j) • y := by
      refine congruent_up_to_unit_congr hn (fun D i => ?_) fun D i => rfl
      rw [← mul_smul, ← map_mul, (torus_elements_commute X _ _ D (t i) (t i)).eq]
    have e2 : con_103 p (fun D i => unit_action_hom ((X.sq_box_card_le_pow (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i)) •
          unit_action_hom ((X.sq_box_card_le_pow (Finsupp.single j 1)).tor p D (t i) ^ j) • y)
        fun D i => unit_action_hom ((X.sq_box_card_le_pow (Finsupp.single j 1)).tor p D (t i) ^ j *
          torsion_unit_product (fun l => X.padic_value_prime_zpow l) p D (t i) j) • y := by
      refine congruent_up_to_unit_congr hi (fun D i => ?_) fun D i => ?_
      · rw [← mul_smul, ← mul_smul, ← map_mul, ← map_mul, ((torus_elements_commute X _ _ D (t i) (t i)).pow_right j).eq]
      · rw [map_mul, mul_smul]
    exact ha.trans (e1.trans e2)

end PrimeMeasureIdentities

open PrimeMeasureIdentities in
theorem signed_level_neg_torsion {m : ℕ} {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ) (r : ℕ) {y : Ω.F}
    (hy : ∀ k, signed_level_condition (X.sq_box_card_le_pow k) p fun _ (_ : Unit) => y) (t : ℕ → (padic_matrix_set_transform p)ˣ) :
    con_103 p (fun D (_ : Unit) =>
            unit_action_hom ((X.sq_box_card_le_pow (-∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (l : ℤ))).tor p D (t D))⁻¹ • y)
      (fun D _ => unit_action_hom (torsion_unit_product (fun l => X.padic_value_prime_zpow l) p D (t D) (r + 1)) • y) := by
  have hs : ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (l : ℤ) =
      ∑ l ∈ Finset.range (r + 1), Finsupp.single l (l : ℤ) :=
    Fin.sum_univ_eq_sum_range (fun l => Finsupp.single l (l : ℤ)) (r + 1)
  have hy' : ∀ k, signed_level_condition (X.sq_box_card_le_pow k) p fun _ (_ : ℕ) => y := fun k => signed_level_const_of_unit (hy k) ℕ
  rw [hs]
  have h1 := inverse_torus_action_congruent_up_to_unit X (hy' (∑ l ∈ Finset.range (r + 1), Finsupp.single l (l : ℤ))) t
  have h2 := signed_level_sum_single X hy' t (r + 1)
  exact (h1.trans h2).comp fun D (_ : Unit) => D

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDistribution_8
