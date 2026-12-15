module
public import P.Sized_M66245

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Field
open AbcStatement_1 NumberField Height MvPolynomial Module

private lemma effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded_1 g P) : Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private lemma alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, effective_form_bound_mono h hb, hz⟩

private lemma bounded_of_variable_or_constant {σ : Type} (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma prime_power_window_bounds_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private lemma iterate_le_of_theta_locus_1 {G G' : ℕ → ℕ} (hL : Lift G G') (b : ℕ) : G (G b) ≤ G' b :=
  (Function.monotone_iterate_of_id_le (prime_power_window_bounds_1 hL.1) (by norm_num : 2 ≤ 99) b).trans (hL.2 b)

private lemma ht_nonneg_of_number_field {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma place_aeval {ι K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) (w : ι → K)
    (hw : ∀ l, w l ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun l ↦ z.val (w l)) P := by
  set h_loc_9225 : ι → z.A := fun l ↦ ⟨w l, hw l⟩
  have h1 : (aeval h_loc_9225 P : K) = aeval w P := comp_aeval_apply h_loc_9225 z.A.subtype.toIntAlgHom P
  have h2 : z.φ (aeval h_loc_9225 P) = aeval (fun l ↦ z.φ (h_loc_9225 l)) P :=
    comp_aeval_apply h_loc_9225 z.φ.toIntAlgHom P
  have wed_100 : ∀ x : z.A, z.val x = z.φ x := fun x ↦ by simp [FieldValuedPoint.val]
  refine ⟨h1 ▸ (aeval h_loc_9225 P).2, ?_⟩
  rw [← h1, wed_100, h2]
  exact congrArg (aeval · P) (funext fun l ↦ (wed_100 (h_loc_9225 l)).symm)

private lemma residue_congr_mul {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  simp only [FieldValuedPoint.val, hx, hy, mul_mem hx hy, dite_true, ← map_mul]
  rfl

private lemma val_100 {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) : z.val 1 = 1 := by
  simp only [FieldValuedPoint.val, one_mem, dite_true, ← map_one z.φ]
  rfl

theorem lift_radial_finite_bound : lift_radial_finite_bound_1 := by
  classical
  intro G G' hL hS hQ E g ι _ w S hw h_finite_53 h_loc_10887
  have hq : ∀ f ∈ S, Quo_100 (G g) w f := fun f hf ↦
    hS.2.2.2.2.1 E g ι w f hw (h_finite_53.2 f hf) (h_loc_10887 f hf)
  choose a b ha hb analytic_polynomial_condition_of_special_linear hab using hq
  let d : S → E.K := fun f ↦ (aeval w (b f.1 f.2))⁻¹
  refine ⟨Finset.univ.image w ∪ S.attach.image d, ⟨?_, ?_⟩, ?_⟩
  · refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_image_le (s := Finset.univ) (f := w)
    have h2 := Finset.card_image_le (s := S.attach) (f := d)
    rw [Finset.card_univ] at h1
    rw [Finset.card_attach] at h2
    have h3 : g + g ≤ (g + 2) ^ (g + 2) :=
      calc g + g ≤ (g + 2) ^ 2 := by nlinarith
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 := hL.1.2 g
    have h5 := prime_power_window_bounds_1 hL.1 (G g)
    have abv_100 := iterate_le_of_theta_locus_1 hL g
    have h7 := hw.2.1
    have h_loc_9582 := h_finite_53.1
    omega
  · have hg : g ≤ G' g := (prime_power_window_bounds_1 hL.1 g).trans ((prime_power_window_bounds_1 hL.1 _).trans (iterate_le_of_theta_locus_1 hL g))
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_attach]
    rintro x (⟨l, rfl⟩ | ⟨f, rfl⟩)
    · exact alg_111 hg (hw.2.2 l)
    · refine alg_111 (iterate_le_of_theta_locus_1 hL g) ((hS.2.1 E (G g) ι).1 w (d f)
        (fun l ↦ alg_111 (prime_power_window_bounds_1 hL.1 g) (hw.2.2 l)) ⟨1, b f.1 f.2, bounded_of_variable_or_constant _,
          hb f.1 f.2, analytic_polynomial_condition_of_special_linear f.1 f.2, ?_⟩)
      rw [mul_inv_cancel₀ (analytic_polynomial_condition_of_special_linear f.1 f.2), map_one]
  · intro F _ _ z hz f hf
    have h_lt_62 : ∀ l, w l ∈ z.A := fun l ↦
      hz _ (Finset.mem_union_left _ (Finset.mem_image_of_mem w (Finset.mem_univ l)))
    have h_le_1245 : d ⟨f, hf⟩ ∈ z.A :=
      hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem d (Finset.mem_attach S ⟨f, hf⟩)))
    obtain ⟨h_le_6884, hav⟩ := place_aeval z w h_lt_62 (a f hf)
    obtain ⟨h_loc_5200, hbv⟩ := place_aeval z w h_lt_62 (b f hf)
    have hfeq : f = aeval w (a f hf) * d ⟨f, hf⟩ :=
      (eq_mul_inv_iff_mul_eq₀ (analytic_polynomial_condition_of_special_linear f hf)).2 (by rw [mul_comm]; exact hab f hf)
    have hfA : f ∈ z.A := hfeq ▸ mul_mem h_le_6884 h_le_1245
    have eva_108 : aeval (fun l ↦ z.val (w l)) (b f hf) ≠ 0 := by
      intro h0
      have h := residue_congr_mul z h_loc_5200 h_le_1245
      rw [mul_inv_cancel₀ (analytic_polynomial_condition_of_special_linear f hf), val_100, hbv, h0, zero_mul] at h
      exact one_ne_zero h
    have hquot : Quo_100 (G g) (fun l ↦ z.val (w l)) (z.val f) :=
      ⟨a f hf, b f hf, ha f hf, hb f hf, eva_108, by rw [← hbv, ← hav, ← residue_congr_mul z h_loc_5200 hfA, hab f hf]⟩
    refine (hQ (G g) F ι _ _ hquot).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · exact_mod_cast iterate_le_of_theta_locus_1 hL g
    · exact add_nonneg zero_le_one (Finset.sum_nonneg fun l _ ↦ ht_nonneg_of_number_field _)

end w_arith.V.EffectiveForm_1.Field
