import P.FgAdjoinAndIsTranscendenceBasis_M69025
import P.AnalyticGroupCoordinatesAtOne_M52838
import P.ProjectiveMatrixDescent_M46529

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : B} {b : Fin k → B} {u : GaloisEquivariantPlaneData k d}
  {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → B →ₐ[ℂ] ℂ}


private theorem mem_root_set_iff_is_root {p : ℂ[X]} (hp : p.Monic) {Y : ℂ} : Y ∈ p.rootSet ℂ ↔ p.IsRoot Y := by
  rw [mem_rootSet, coe_aeval_eq_eval]
  exact and_iff_right hp.ne_zero

theorem zero_locus_eq_singleton_fiber (u : GaloisEquivariantPlaneData k d) (Δ : MvPolynomial (Fin 1) ℂ) (ξ : Fin 1 → ℂ) :
    (exists_bounded_integer_arrays u Δ).exists_nearby_value_with_bounded_finset ξ = u.has_100 {ξ 0} := by
  ext z
  simp only [BoundaryClosedFlags.exists_nearby_value_with_bounded_finset, exists_bounded_integer_arrays, GaloisEquivariantPlaneData.has_100, mem_inter_iff, mem_ofPred_eq, mem_univ, true_and, mem_preimage,
    mem_singleton_iff, funext_iff, Fin.forall_fin_one]
  exact and_comm

theorem smooth_coordinates_of_local_inverse (hF : differential_field_condition) {γ : ℕ} (hB : laurent_subalgebra_condition B γ) (hk : 0 < k) (hφ : laurent_series_condition k φ.1)
    (hf : laurent_series_condition (k + 1) f.1) (he : alg_hom_eq_of_separable_pow u.1 φ f = 0) (hb : Dua_100 φ b)
    (hx : ∀ z ∈ u.has_100 univ, x z φ = z.1 ∧ x z f = z.2) : AnalyticGroupCoordinatesAtOne φ f b u x := by
  obtain ⟨-, -, hfin, hu⟩ := hF B γ k φ f hB hk hφ hf
  obtain ⟨h_loc_11972, hT⟩ := hu d u he
  exact ⟨hk, hb, hfin, h_loc_11972, fun T => (hT T).1, fun T => (hT T).2.1, fun T => (hT T).2.2, hx⟩

theorem exists_local_branches (hF : differential_field_condition) {γ : ℕ} (hB : laurent_subalgebra_condition B γ) (hk : 0 < k) (hφ : laurent_series_condition k φ.1)
    (hf : laurent_series_condition (k + 1) f.1) (he : alg_hom_eq_of_separable_pow u.1 φ f = 0) :
    ∃ (b : Fin k → B) (x : ℂ × ℂ → B →ₐ[ℂ] ℂ), AnalyticGroupCoordinatesAtOne φ f b u x := by
  classical
  obtain ⟨⟨b, hb⟩, -, -, hu⟩ := hF B γ k φ f hB hk hφ hf
  obtain ⟨h_loc_11972, hT⟩ := hu d u he
  have hw : ∀ z ∈ u.has_100 univ, ∃ w : B →ₐ[ℂ] ℂ, w φ = z.1 ∧ w f = z.2 := fun z hz =>
    ((hT z.1).2.2 hz.2.1).surjOn ((mem_root_set_iff_is_root (hT z.1).1).2 hz.2.2)
  obtain ⟨T, hs⟩ := h_loc_11972.exists
  obtain ⟨Y, hY⟩ := IsAlgClosed.exists_root (u.F T) (natDegree_pos_iff_degree_pos.1 ((hT T).2.1.symm ▸ hk)).ne'
  obtain ⟨w₀, -⟩ := hw (T, Y) ⟨mem_univ _, hs, hY⟩
  refine ⟨b, fun z => if h : z ∈ u.has_100 univ then (hw z h).choose else w₀,
    smooth_coordinates_of_local_inverse hF hB hk hφ hf he hb fun z hz => ?_⟩
  rw [dite_eq_left hz]
  exact (hw z hz).choose_spec

theorem AnalyticGroupCoordinatesAtOne.homogeneous_system_ncard (H : AnalyticGroupCoordinatesAtOne φ f b u x) {T : ℂ} (hT : (u.F T).Separable) : (homogeneous_system_of_integral_extension φ T).ncard = k := by
  refine (H.bijOn T hT).ncard_eq.trans (Eq.trans ?_ (H.natDegree T))
  rw [← card_rootSet_eq_natDegree (K := ℂ) hT (IsAlgClosed.splits _), ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq]

theorem AnalyticGroupCoordinatesAtOne.eval_pair_mem_curve (H : AnalyticGroupCoordinatesAtOne φ f b u x) {w : B →ₐ[ℂ] ℂ} (hw : (u.F (w φ)).Separable) :
    (w φ, w f) ∈ u.has_100 univ ∧ x (w φ, w f) = w := by
  have hb := H.bijOn _ hw
  have hz : (w φ, w f) ∈ u.has_100 univ :=
    ⟨mem_univ _, hw, (mem_root_set_iff_is_root (H.monic _)).1 (hb.mapsTo (x := w) rfl)⟩
  exact ⟨hz, hb.injOn (H.point _ hz).1 rfl (H.point _ hz).2⟩

theorem AnalyticGroupCoordinatesAtOne.smooth_local_coordinate_fiber_condition (H : AnalyticGroupCoordinatesAtOne φ f b u x) {T : ℂ} (hT : (u.F T).Separable) :
    BijOn x (u.has_100 {T}) (homogeneous_system_of_integral_extension φ T) := by
  have hp : ∀ z ∈ u.has_100 {T}, x z φ = z.1 ∧ x z f = z.2 := fun z hz => H.point z ⟨mem_univ _, hz.2⟩
  refine ⟨fun z hz => (hp z hz).1.trans hz.1, fun z hz z' hz' e => Prod.ext ?_ ?_, fun w hw => ?_⟩
  · rw [← (hp z hz).1, e, (hp z' hz').1]
  · rw [← (hp z hz).2, e, (hp z' hz').2]
  · obtain rfl : w φ = T := hw
    obtain ⟨hz, e⟩ := H.eval_pair_mem_curve hT
    exact ⟨(w φ, w f), ⟨rfl, hz.2⟩, e⟩

theorem AnalyticGroupCoordinatesAtOne.integral_frame_root_estimate (H : AnalyticGroupCoordinatesAtOne φ f b u x) {y : B} (h : ∀ z ∈ u.has_100 univ, x z y = 0) : y = 0 := by
  obtain ⟨q, hq, -⟩ := H.basis y
  have h₀ : ∀ᶠ T in Filter.cofinite, ∀ a, (q a).IsRoot T := H.cofinite.mono fun T hT a => by
    refine congrFun (H.basis.coeff_eq_zero_of_homogeneous_system (c := fun a => (q a).eval T) H.pos (H.homogeneous_system_ncard hT) fun w hw => ?_) a
    obtain ⟨z, hz, rfl⟩ := (H.smooth_local_coordinate_fiber_condition hT).surjOn hw
    rw [← map_sum_aeval_mul hw, ← hq]
    exact h z ⟨mem_univ _, hz.2⟩
  have h₁ : ∀ a, q a = 0 := fun a =>
    eq_zero_of_infinite_isRoot _ (infinite_of_finite_compl (h₀.mono fun _ hT => hT a))
  simp [hq, h₁]

theorem AnalyticGroupCoordinatesAtOne.monic_specialization_bound (H : AnalyticGroupCoordinatesAtOne φ f b u x) : ∃ N : ℂ[X], (∀ T, (u.F T).Separable → N.eval T ≠ 0) ∧
    ∀ y, ∃ P : Fin k → ℂ[X], ∀ z ∈ u.has_100 univ, N.eval z.1 * x z y = ∑ i, (P i).eval z.1 * z.2 ^ (i : ℕ) := by
  obtain ⟨N, hN⟩ := H.basis.projective_matrix_descent fun i => f ^ (i : ℕ)
  refine ⟨N.det, fun T hT e => ?_, fun y => ?_⟩
  · obtain ⟨w, hw, hr⟩ := exists_injective_homogeneous_enumeration H.pos (H.homogeneous_system_ncard hT)
    have hm : ∀ i, w i ∈ homogeneous_system_of_integral_extension φ T := fun i => hr ▸ mem_range_self i
    have hd := det_eval_basis_change hm hN
    rw [e, zero_mul] at hd
    refine Matrix.det_vandermonde_ne_zero_iff.2
      (fun i j hij => hw ((H.bijOn T hT).injOn (hm i) (hm j) hij) : Function.Injective fun i => w i f) ?_
    rw [← hd]
    congr 1
    ext i a
    simp [Matrix.vandermonde_apply]
  · obtain ⟨q, hq, -⟩ := H.basis y
    refine ⟨fun i => (N.updateRow i q).det, fun z hz => ?_⟩
    obtain ⟨h₁, h₂⟩ := H.point z hz
    have e := congrArg (x z) (aeval_det_mul_eq_sum_update_row hN hq)
    rw [map_sum_aeval_mul h₁, map_mul, apply_aeval_eq_eval, h₁] at e
    simpa only [map_pow, h₂] using e

theorem AnalyticGroupCoordinatesAtOne.continuous_on_coordinate_evaluation (H : AnalyticGroupCoordinatesAtOne φ f b u x) (y : B) : ContinuousOn (fun z => x z y) (u.has_100 univ) := by
  obtain ⟨N, hN, hP⟩ := H.monic_specialization_bound
  obtain ⟨P, hP⟩ := hP y
  have hc : ContinuousOn (fun z : ℂ × ℂ => (∑ i, (P i).eval z.1 * z.2 ^ (i : ℕ)) / N.eval z.1) (u.has_100 univ) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => hN _ hz.2.1
  exact hc.congr fun z hz => (eq_div_iff (hN _ hz.2.1)).2 ((mul_comm _ _).trans (hP z hz))

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
