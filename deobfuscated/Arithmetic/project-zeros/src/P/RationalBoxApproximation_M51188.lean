module

public import P.FinitePolynomialSystemEstimate_M04780
public import P.SiegelScaleBounds_M04396
public import P.SquareCornerBounds_M08298
public import P.AffineRelationSystem_M78906

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

open Classical

variable (w : com_125.FlatUltrafilterModel)

def finite_ball_condition (sc : RationalUltrascale) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) (lo U zc : ℝ) : Prop :=
  ∀ P : RootEnumerationCertificate, P.AffineRelationSystem m k₀ k₁ →
    (∀ (Q : ℕ) [NeZero Q], lo ≤ Real.log Q → Real.log Q ≤ U → Nonempty (w.InvariantPairApproximation sc Q (P.concatenate_intervals h η))) ∧
      ∀ (q : ℕ) [NeZero q], zc ≤ Real.log q → Real.log q ≤ U →
        ∃ ζ : ResidueCellEstimate w sc q (P.concatenate_intervals h η), prime_power_residue_family_condition.ResidueMomentBounds ζ

variable {σ : Type} [Fintype σ] [DecidableEq σ]

structure RationalBoxApproximation (sc : RationalUltrascale) (h η : ℝ) (P : σ → RootEnumerationCertificate) (q : σ → ℕ) [∀ α, NeZero (q α)] (D R o ε : ℝ) where
  ζ : ∀ α, ResidueCellEstimate w sc (q α) ((P α).concatenate_intervals h η)
  good : ∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)
  y : Inv_100 w (Box q)
  rat : cartier_image_condition y R D o
  mab_100 : SquareCornerBounds y (Inv_100.wei_100 fun α => (ζ α).toInv_100) (ε * Real.sqrt (Fintype.card σ))

variable {w}

def DominatedFunctional (sc : RationalUltrascale) (h η : ℝ) {q : σ → ℕ} [∀ α, NeZero (q α)] (y : Inv_100 w (Box q)) (P₁ : σ → RootEnumerationCertificate)
    (q₁ : σ → ℕ) [∀ α, NeZero (q₁ α)] (δ₁ : ℝ) : Prop :=
  ∀ J : ∀ α, w.InvariantPairApproximation sc (q₁ α) ((P₁ α).concatenate_intervals h η),
    Le combine_residue_families_1 y (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100) (δ₁ * Real.sqrt (Fintype.card σ))

namespace endpoint_order_condition

variable {Pl h_arg_11590 : Type} [Fintype Pl] [DecidableEq Pl] (e : endpoint_order_condition Pl h_arg_11590 σ) {q : σ → ℕ}

def evaluate_linear_data (v : ℤ) (X : Box q) (π : Pl) : ℤ :=
  (((X (e.up π)).val : ℤ) + v * ((X (e.lo π)).val : ℤ)) / (q (e.up π) : ℤ)

def box_place_label (v : ℤ) (X : Box q) : Pl → Fin 2 := fun π => if e.evaluate_linear_data v X π = 0 then 0 else 1

def skew_adjoint_of_hermitian_contraction (a : ℕ) (q : σ → ℕ) : σ → ℕ := fun α =>
  match e.symm α with
  | Sum.inl (_, i) => if i = 0 then a * q α else q α / a
  | Sum.inr _ => q α

def AuxiliarySizeBounds (a : ℕ) (q : σ → ℕ) : Prop := 1 ≤ a ∧ ∀ π, a ∣ q (e.lo π)

def box_place_index (a : ℕ) (X' : Box (e.skew_adjoint_of_hermitian_contraction a q)) (π : Pl) : ℕ :=
  a * (X' (e.lo π)).val + (X' (e.up π)).val % a

def box_place_weight (a : ℕ) (w : ℤ) (X' : Box (e.skew_adjoint_of_hermitian_contraction a q)) (π : Pl) : ℤ :=
  (((X' (e.up π)).val / a : ℕ) : ℤ) - ((X' (e.lo π)).val : ℤ) - w * (e.box_place_index a X' π : ℤ)

def ex (a : ℕ) (w : ℤ) (X' : Box (e.skew_adjoint_of_hermitian_contraction a q)) : Box q := fun α =>
  match e.symm α with
  | Sum.inl (π, i) => if i = 0 then ((e.box_place_weight a w X' π : ℤ) : ZMod (q α)) else ((e.box_place_index a X' π : ℕ) : ZMod (q α))
  | Sum.inr _ => ((X' α).val : ZMod (q α))

theorem card_auxiliary_box_eq [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] (ha : e.AuxiliarySizeBounds a q) :
    Fintype.card (Box (e.skew_adjoint_of_hermitian_contraction a q)) = Fintype.card (Box q) := by
  haveI : Fintype h_arg_11590 := Fintype.ofInjective (fun j => e (Sum.inr j)) fun j j' h => Sum.inr_injective (e.injective h)
  simp only [Box, Fintype.card_pi, ZMod.card]
  rw [← e.prod_comp (fun α => e.skew_adjoint_of_hermitian_contraction a q α), ← e.prod_comp (fun α => q α), Fintype.prod_sum_type,
    Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  simp only [skew_adjoint_of_hermitian_contraction, Equiv.symm_apply_apply, Fin.prod_univ_two]
  congr 1
  refine Finset.prod_congr rfl fun π _ => ?_
  have hd : a ∣ q (e (Sum.inl (π, 1))) := ha.2 π
  simp only [show (1 : Fin 2) ≠ 0 from by decide, if_true, if_false]
  rw [mul_comm a, mul_assoc, Nat.mul_div_cancel' hd]

theorem injective_box_extension [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] (ha : e.AuxiliarySizeBounds a q)
    (w : ℤ) : Function.Injective (e.ex (q := q) a w) := by
  intro X Y hXY
  have ha0 : 0 < a := ha.1
  have h_le_892 : ∀ π, e.skew_adjoint_of_hermitian_contraction a q (e.lo π) = q (e.lo π) / a := fun π => by
    simp [skew_adjoint_of_hermitian_contraction, lo, Equiv.symm_apply_apply]
  have h_loc_16437 : ∀ π, e.skew_adjoint_of_hermitian_contraction a q (e.up π) = a * q (e.up π) := fun π => by
    simp [skew_adjoint_of_hermitian_contraction, up, Equiv.symm_apply_apply]
  have hei_109 : ∀ (Z : Box (e.skew_adjoint_of_hermitian_contraction a q)) (π : Pl), e.box_place_index a Z π < q (e.lo π) := fun Z π => by
    have h1 : (Z (e.lo π)).val < q (e.lo π) / a := lt_of_lt_of_eq (ZMod.val_lt _) (h_le_892 π)
    have h2 : (Z (e.up π)).val % a < a := Nat.mod_lt _ ha0
    have h3 : a * ((Z (e.lo π)).val + 1) ≤ a * (q (e.lo π) / a) := Nat.mul_le_mul_left a h1
    have h4 : a * (q (e.lo π) / a) ≤ q (e.lo π) := Nat.mul_div_le _ _
    simp only [box_place_index]
    nlinarith
  have hL : ∀ π, e.box_place_index a X π = e.box_place_index a Y π := fun π => by
    have h := congrFun hXY (e.lo π)
    have hs : e.symm (e.lo π) = Sum.inl (π, 1) := e.symm_apply_apply _
    simp only [ex, hs, show (1 : Fin 2) ≠ 0 from by decide, if_false] at h
    have h' := congrArg ZMod.val h
    rwa [ZMod.val_cast_of_lt (hei_109 X π), ZMod.val_cast_of_lt (hei_109 Y π)] at h'
  have h_loc_6854 : ∀ π, (X (e.lo π)).val = (Y (e.lo π)).val ∧ (X (e.up π)).val % a = (Y (e.up π)).val % a :=
    fun π => by
      have h := hL π
      simp only [box_place_index] at h
      have hx : (X (e.up π)).val % a < a := Nat.mod_lt _ ha0
      have hy : (Y (e.up π)).val % a < a := Nat.mod_lt _ ha0
      have e1 : (a * (X (e.lo π)).val + (X (e.up π)).val % a) / a = (X (e.lo π)).val := by
        rw [Nat.mul_add_div ha0, Nat.div_eq_of_lt hx, add_zero]
      have e2 : (a * (Y (e.lo π)).val + (Y (e.up π)).val % a) / a = (Y (e.lo π)).val := by
        rw [Nat.mul_add_div ha0, Nat.div_eq_of_lt hy, add_zero]
      have spe_100 : (X (e.lo π)).val = (Y (e.lo π)).val := by rw [← e1, ← e2, h]
      refine ⟨spe_100, ?_⟩
      rw [spe_100] at h
      omega
  have hU : ∀ π, (X (e.up π)).val = (Y (e.up π)).val := fun π => by
    have h := congrFun hXY (e.up π)
    have hs : e.symm (e.up π) = Sum.inl (π, 0) := e.symm_apply_apply _
    simp only [ex, hs, if_true] at h
    have h_loc_20566 := hL π
    obtain ⟨hlo, orbit_height⟩ := h_loc_6854 π
    simp only [box_place_weight, h_loc_20566, hlo, Int.cast_sub] at h
    have h2 : (((X (e.up π)).val / a : ℕ) : ZMod (q (e.up π))) = (((Y (e.up π)).val / a : ℕ) : ZMod (q (e.up π))) := by
      have h3 := sub_left_injective (sub_left_injective h)
      exact_mod_cast h3
    have h_lt_490 : (X (e.up π)).val / a < q (e.up π) :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt _) (h_loc_16437 π))
    have h_lt_552 : (Y (e.up π)).val / a < q (e.up π) :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt _) (h_loc_16437 π))
    have h4 := congrArg ZMod.val h2
    rw [ZMod.val_cast_of_lt h_lt_490, ZMod.val_cast_of_lt h_lt_552] at h4
    rw [← Nat.div_add_mod (X (e.up π)).val a, ← Nat.div_add_mod (Y (e.up π)).val a, h4, orbit_height]
  funext α
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, i⟩ | j
  · fin_cases i
    · exact ZMod.val_injective _ (hU π)
    · exact ZMod.val_injective _ (h_loc_6854 π).1
  · have h := congrFun hXY (e (Sum.inr j))
    simp only [ex, Equiv.symm_apply_apply] at h
    have hq : e.skew_adjoint_of_hermitian_contraction a q (e (Sum.inr j)) = q (e (Sum.inr j)) := by simp [skew_adjoint_of_hermitian_contraction, Equiv.symm_apply_apply]
    have hx : (X (e (Sum.inr j))).val < q (e (Sum.inr j)) := lt_of_lt_of_eq (ZMod.val_lt _) hq
    have hy : (Y (e (Sum.inr j))).val < q (e (Sum.inr j)) := lt_of_lt_of_eq (ZMod.val_lt _) hq
    have h4 := congrArg ZMod.val h
    rw [ZMod.val_cast_of_lt hx, ZMod.val_cast_of_lt hy] at h4
    exact ZMod.val_injective _ h4

theorem extended_padic_condition [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] (ha : e.AuxiliarySizeBounds a q) (w : ℤ) :
    padic_coefficient_condition (e.ex (q := q) a w) := by
  have hb : Function.Bijective (e.ex (q := q) a w) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨e.injective_box_extension ha w, e.card_auxiliary_box_eq ha⟩
  exact Ari_102.PrimeLocalAnalysis.uniform_fibers_of_equiv (Equiv.ofBijective _ hb)

def box_place_weight_1 (a : ℕ) (w : ℤ) (X' : Box (e.skew_adjoint_of_hermitian_contraction a q)) (π : Pl) : ℤ :=
  ((a : ℤ) * (((e.ex a w X' (e.up π)).val : ℤ) + w * ((e.ex a w X' (e.lo π)).val : ℤ)) +
      ((e.ex a w X' (e.lo π)).val : ℤ) - ((X' (e.up π)).val : ℤ)) / ((a : ℤ) * q (e.up π))

def box_place_color (a : ℕ) (w : ℤ) (X' : Box (e.skew_adjoint_of_hermitian_contraction a q)) : Pl → Fin 3 := fun π =>
  if e.box_place_weight_1 a w X' π = 0 then 0 else if e.box_place_weight_1 a w X' π = 1 then 1 else 2

def transform_box {q' : σ → ℕ} (X : Box q') : Box q' := fun α => if e.residue_index_condition_1 α then 0 else X α

def restrict_series_degree {q' : σ → ℕ} (X : Box q') : Box q' := fun α => if e.residue_index_condition_1 α then X α else 0

def int_100 [∀ α, NeZero (q α)] (v : ℤ) (y : Inv_100 w (Box q)) : Inv_100 w (Box q) :=
  square_corner_bounds_map 1 (e.box_place_label v) (exi_108 (e.finite_polynomial_system_estimate v) (e.prime_system_estimate v) y)

def inv_100 [∀ α, NeZero (q α)] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (wi : ℤ) (t : ℝ≥0)
    (R : ℕ) {a : ℕ} (ha : e.AuxiliarySizeBounds a q) [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] (y : Inv_100 w (Box q)) :
    Inv_100 w (Box (e.skew_adjoint_of_hermitian_contraction a q)) :=
  exists_annihilator_mod_principal 1 e.transform_box e.restrict_series_degree
    (square_corner_bounds_map 1 (e.box_place_color a wi)
      (exi_108 (e.ex a wi) (e.extended_padic_condition ha wi)
        (has_100 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => e.int_100 (ν v) y)))

def exists_scaled_comparison_maps (h η lam : ℝ) (k : ℤ) : ℝ≥0 := Real.toNNReal (h * Real.exp ((k + 1) * η) / lam)

def weighted_root_certificates (P : σ → RootEnumerationCertificate) (f : σ → ℤ → ℕ) (φ : ℤ → ℝ≥0) : σ → RootEnumerationCertificate := fun α j k =>
  match e.symm α with
  | Sum.inl (π, i) =>
      if j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k then
        (if i = 0 then P α j k - φ k else P α j k + φ k)
      else P α j k
  | Sum.inr _ => P α j k

end endpoint_order_condition

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility
