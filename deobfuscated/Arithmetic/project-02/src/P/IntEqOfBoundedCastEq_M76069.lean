import P.DisjointIndexBlocks_M18618
import P.PrimePowPos_M84837

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm

private theorem height_sub_int_le (hF : log_residue_norm_and_arithmetic_bounds) {F : Type} [Field F] [NumberField F]
    (s : 𝓞 F) {N : ℤ} {H : ℕ} (hN : |N| ≤ H) : lie_hom_of_commutator (s - (N : 𝓞 F)) ≤ lie_hom_of_commutator s + H + 1 := by
  obtain ⟨-, -, -, -, hneg, -, hint, -⟩ := hF (N : 𝓞 F) s
  obtain ⟨-, -, -, log_height_add_le_of_finrank_le, -⟩ := hF s (-(N : 𝓞 F))
  have h_loc_19003 : |(N : ℝ)| ≤ (H : ℝ) := by exact_mod_cast hN
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (H : ℝ) ≤ Real.exp H := by linarith [Real.add_one_le_exp (H : ℝ)]
  have hN' := hint N H (Nat.cast_nonneg H) (h_loc_19003.trans parabolic_lie_automorphism_exp_of_nilpotent_ad)
  rw [sub_eq_add_neg]
  linarith

private theorem int_eq_of_bounded_cast_eq {p H : ℕ} {a b : ℤ} (hp : 2 * H < p) (ha : |a| ≤ H)
    (hb : |b| ≤ H) (e : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have hd : (p : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  obtain ⟨evr_100, blm_100⟩ := abs_le.1 hb
  have hlt : |b - a| < (p : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
  exact (Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd hd hlt)).symm

theorem number_field_residue_bound : global_condition := by
  intro hM hF A n S k R H N z C s X T hs hH hX hT
  have L := hM S
  obtain ⟨f, g, hfg, hg, h_loc_10644⟩ := S.exists_bihomogeneous_coordinates.has_100.red C
  have h_loc_23798 : (0 : ℝ) ≤ 2 * (k * R) := by positivity
  have hg' : prime_weight_threshold_condition g (2 * (k * R) * X) :=
    ⟨hg.1, fun t => (hg.2 t).trans (mul_le_mul_of_nonneg_left hX h_loc_23798)⟩
  have m1 := L.small_outside_exception hfg hg' S.inv_sq_pos
  have exh_100 : ∀ v, log_residue_norm (s - (N v : A.Pol_101)) ≤ T := fun v =>
    (hF (s - (N v : A.Pol_101)) 0).2.1.trans ((height_sub_int_le hF s (C.le v)).trans hT)
  have dot_product_singleton_words := L.all Finset.univ (2 * T) (fun v P => IsUnit (P.2 (s - (N v : A.Pol_101))))
    fun v _ => L.unit _ T (sub_ne_zero.2 (hs v)) (exh_100 v)
  have ad_cube_apply_eq_ad_apply : S.hol_101 0 fun P : A.IntegralFieldRealization => Function.Injective fun v => (N v : ZMod P.1) :=
    L.of_forall fun P hP v w e =>
      C.inj (int_eq_of_bounded_cast_eq (hH.trans_le (S.hP P hP).1) (C.le v) (C.le w) e)
  refine L.mono (L.and (L.and ad_cube_apply_eq_ad_apply dot_product_singleton_words) m1) ?_ ?_
  · simp only [Finset.card_univ, Fintype.card_fin]
    exact le_of_eq (by ring)
  · rintro P hP ⟨⟨hinj, hunit⟩, hfP⟩
    have hu : ∀ v, IsUnit (P.2 s - (N v : witt_vector_ring P.1)) := fun v => by
      simpa only [map_sub, map_intCast] using hunit v (Finset.mem_univ v)
    refine ⟨hinj, hu, Real.le_sqrt_of_sq_le ?_⟩
    calc _ ≤ 4 * (k * R) * f P := h_loc_10644 P s (hH.trans_le (S.hP P hP).1) hu
      _ ≤ 4 * (k * R) * S.η := mul_le_mul_of_nonneg_left hfP (by positivity)

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets
