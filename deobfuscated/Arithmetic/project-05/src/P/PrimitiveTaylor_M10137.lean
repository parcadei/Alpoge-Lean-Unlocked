module

public import P.DiagonalBound_M89310
public import P.ResultantCompAddConst_M73014
public import Mathlib.NumberTheory.MahlerMeasure

@[expose] public section

namespace Corollaries_1.NumberFieldPolynomials_4

open Polynomial w_arith.V.EffectiveForm_1

private theorem exists_root_free_block {f : ℤ[X]} (hf : f ≠ 0) (L : ℕ) :
    ∃ b ≤ f.natDegree, ∀ i < L, f.eval ((b * L + i : ℕ) : ℤ) ≠ 0 := by
  classical
  set Z := (Finset.range ((f.natDegree + 1) * L)).filter fun n : ℕ => f.eval (n : ℤ) = 0
  have int_109 : Z.card ≤ f.natDegree := by
    refine (Finset.card_le_card_of_injOn (fun n : ℕ => (n : ℤ)) (t := f.roots.toFinset)
      (fun n hn => ?_) fun m _ n _ h => ?_).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' f))
    · simp only [Z, Finset.mem_coe, Finset.mem_filter] at hn
      simp [hf, hn.2]
    · exact Nat.cast_injective h
  have hcard : (Z.image (· / L)).card < (Finset.range (f.natDegree + 1)).card := by
    rw [Finset.card_range]
    exact Nat.lt_succ_of_le (Finset.card_image_le.trans int_109)
  obtain ⟨b, hb, h_le_6652⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  rw [Finset.mem_range] at hb
  refine ⟨b, Nat.lt_succ_iff.mp hb, fun i hi h0 => h_le_6652 (Finset.mem_image.mpr
    ⟨b * L + i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, h0⟩, ?_⟩)⟩
  · calc b * L + i < (b + 1) * L := by rw [add_mul, one_mul]; omega
      _ ≤ (f.natDegree + 1) * L := Nat.mul_le_mul_right _ hb
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add]

private theorem primitive_taylor {g : ℤ[X]} (hg : g.IsPrimitive) (a : ℤ) :
    (taylor a g).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd] at hg ⊢
  intro d hd
  refine hg d ?_
  simpa [taylor_taylor] using map_dvd (taylorAlgHom (-a)) hd

private theorem norm_root_le_mahler_measure_1 {q : ℂ[X]} (hlc : 1 ≤ ‖q.leadingCoeff‖) {w : ℂ}
    (hw : q.IsRoot w) : ‖w‖ ≤ q.mahlerMeasure := by
  have hq : q ≠ 0 := by
    rintro rfl
    norm_num at hlc
  calc ‖w‖ ≤ max 1 ‖w‖ := le_max_right _ _
    _ ≤ (q.roots.map fun a => max 1 ‖a‖).prod :=
      Multiset.mem_le_prod_of_one_le (fun a => le_max_left 1 ‖a‖) ((mem_roots hq).mpr hw)
    _ ≤ q.mahlerMeasure := prod_max_one_norm_roots_le_mahlerMeasure_of_one_le_leadingCoeff hlc

private theorem lift_ge_linear_product {G G' : ℕ → ℕ} (hL : Lift G G') (r : ℕ) :
    (r + 1) * (3 * G r + 1) ≤ G' r := by
  have h := hL.1
  have h₁ : r + 1 ≤ G^[1] r := h.weight_lt_of_boundary_bound r
  have hB : G r ≤ G^[1] r := le_rfl
  have h₃ : 3 ≤ G^[2] r := le_trans (by norm_num) (h.thousand_le_majorant r)
  have h₄ : 3 * G r ≤ G^[3] r := h.mat_101 h₃ (h.up hB (by norm_num))
  have h₅ : 3 * G r + 1 ≤ G^[4] r :=
    h.lev_100 h₄ (h.up (le_trans (by norm_num) (h.thousand_le_majorant r)) (by norm_num))
  exact hL.le (h.mat_101 (h.up h₁ (by norm_num)) h₅) (by norm_num)

theorem number_field_polynomial_estimate_43 : number_field_polynomial_condition_15 := by
  intro G G' hL hM r p c hp exists_normalized_moment_derivative hdr hdisc hc h_loc_16502 h_loc_22908
  set B := G r
  set L := 3 * B + 1
  have hlen := lift_ge_linear_product hL r
  obtain ⟨b, hb, h_loc_3813⟩ := exists_root_free_block hp.ne_zero L
  have h_loc_19016 : b ≤ r := hb.trans hdr
  have key (j : ℕ) (hj : j ≤ 2 * B + 1) (z : ℂ) (hz : (p.map (Int.castRingHom ℂ)).IsRoot z) :
      ‖z - ((b * L + j : ℕ) : ℂ)‖ ≤ B := by
    set q := taylor ((b * L + j : ℕ) : ℤ) p
    have h_loc_3709 : q.discr = p.discr := by
      simp only [q, taylor_apply]
      exact discriminant_condition_holds p _
    have hq : (q.map (Int.castRingHom ℂ)).mahlerMeasure ≤ B := by
      refine hM r q c (primitive_taylor hp _) (by rwa [natDegree_taylor])
        (by rwa [h_loc_3709]) hc h_loc_16502 fun i hi => ?_
      have heval : q.eval (i : ℤ) = p.eval ((b * L + (j + i) : ℕ) : ℤ) := by
        rw [taylor_eval]
        push_cast
        ring_nf
      have hlt : b * L + (j + i) < G' r :=
        calc b * L + (j + i) < (b + 1) * L := by rw [add_mul, one_mul]; omega
          _ ≤ (r + 1) * L := Nat.mul_le_mul_right _ (by omega)
          _ ≤ G' r := hlen
      have eva_108 := h_loc_3813 (j + i) (by omega)
      rw [leadingCoeff_taylor, h_loc_3709, heval]
      exact ⟨eva_108, (h_loc_22908 _ hlt).resolve_left eva_108⟩
    refine le_trans (norm_root_le_mahler_measure_1 ?_ ?_) hq
    · rw [leadingCoeff_map_of_injective (RingHom.injective_int _), eq_intCast,
        Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr (primitive_taylor hp _).ne_zero)
    · rw [IsRoot.def, map_taylor, taylor_eval, eq_intCast, Int.cast_natCast, sub_add_cancel]
      exact hz
  have exists_weighted_homogeneous_monic_relation : 0 < (p.map (Int.castRingHom ℂ)).degree := by
    rw [degree_map_eq_of_injective (RingHom.injective_int _)]
    exact natDegree_pos_iff_degree_pos.mp exists_normalized_moment_derivative
  obtain ⟨z, hz⟩ := Complex.exists_root exists_weighted_homogeneous_monic_relation
  have h₀ := key 0 (by omega) z hz
  have h₁ := key (2 * B + 1) le_rfl z hz
  have hdist : ((2 * B + 1 : ℕ) : ℂ) = (z - ((b * L + 0 : ℕ) : ℂ)) -
      (z - ((b * L + (2 * B + 1) : ℕ) : ℂ)) := by
    push_cast
    ring
  have h₂ : ((2 * B + 1 : ℕ) : ℝ) ≤ B + B := by
    rw [← Complex.norm_natCast, hdist]
    exact (norm_sub_le _ _).trans (add_le_add h₀ h₁)
  push_cast at h₂
  linarith

end Corollaries_1.NumberFieldPolynomials_4
