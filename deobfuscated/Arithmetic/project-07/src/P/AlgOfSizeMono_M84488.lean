module
public import P.Sized_M66245

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Field
open AbcStatement_1 NumberField Height MvPolynomial Module

namespace lift_radial_finite_bound_1

theorem prime_power_window_bounds_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) (b + 2))).trans (hG.2 b)

theorem three_mul_le_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : 3 * b ≤ G b := by
  have h1 : 3 * b ≤ (b + 2) ^ 2 := by nlinarith
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  exact h1.trans (h2.trans (hG.2 b))

theorem iterate_le_lift_1 {G G' : ℕ → ℕ} (hL : Lift G G') {n : ℕ} (hn : n ≤ 99) (b : ℕ) : G^[n] b ≤ G' b :=
  (Function.monotone_iterate_of_id_le (prime_power_window_bounds_1 hL.1) hn b).trans (hL.2 b)

theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (hg : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, ⟨exists_weighted_homogeneous_monic_relation, hsum⟩, exi_115⟩ := hx
  exact ⟨H, hH, ⟨exists_weighted_homogeneous_monic_relation.trans hg, hsum.trans (Nat.pow_le_pow_right (by omega) hg)⟩, exi_115⟩

theorem bounded_of_variable_or_constant {σ : Type} (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simp [MvPolynomial.support_one, Nat.one_le_two_pow]

theorem ht_nonneg_of_number_field {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

theorem map_aeval_int {ι A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (v : ι → A)
    (p : MvPolynomial ι ℤ) : φ (aeval v p) = aeval (fun l => φ (v l)) p := by
  induction p using MvPolynomial.induction_on <;> simp_all

theorem val_eq_hom_of_mem {K F : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F) {x : K} (hx : x ∈ z.A) :
    z.val x = z.φ ⟨x, hx⟩ := by
  simp [w_arith.V.FieldValuedPoint.val, hx]

theorem residue_congr_mul {K F : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F) {x x' : K} (hx : x ∈ z.A)
    (hx' : x' ∈ z.A) : z.val (x * x') = z.val x * z.val x' := by
  rw [val_eq_hom_of_mem z hx, val_eq_hom_of_mem z hx', val_eq_hom_of_mem z (z.A.mul_mem hx hx'), ← map_mul]
  rfl

theorem place_aeval {ι K F : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F) {w : ι → K} (hw : ∀ l, w l ∈ z.A)
    (p : MvPolynomial ι ℤ) : aeval w p ∈ z.A ∧ z.val (aeval w p) = aeval (fun l => z.val (w l)) p := by
  let v : ι → z.A := fun l => ⟨w l, hw l⟩
  have he : aeval w p = z.A.subtype (aeval v p) := by
    rw [map_aeval_int]
    rfl
  refine ⟨he ▸ (aeval v p).2, ?_⟩
  have wed_100 : (fun l => z.val (w l)) = fun l => z.φ (v l) := funext fun l => val_eq_hom_of_mem z (hw l)
  rw [wed_100, ← map_aeval_int, val_eq_hom_of_mem z (he ▸ (aeval v p).2)]
  congr 1
  exact Subtype.ext he

end lift_radial_finite_bound_1

open lift_radial_finite_bound_1 in
theorem lift_radial_finite_bound : lift_radial_finite_bound_1 := by
  classical
  intro G G' hL hS hQ E g ι _ w S hw h_finite_53 hgen
  obtain ⟨h_loc_13229, h_le_7038, hwa⟩ := hw
  have hq : ∀ f ∈ S, Quo_100 (G g) w f := fun f hf =>
    hS.2.2.2.2.1 E g ι w f ⟨h_loc_13229, h_le_7038, hwa⟩ (h_finite_53.2 f hf) (hgen f hf)
  choose! num den hnd using hq
  have h_le_7478 : g ≤ G g := prime_power_window_bounds_1 hL.1 g
  have continuous_matrix_eq : G g ≤ G' g := iterate_le_lift_1 hL (n := 1) (by omega) g
  have differential_eq : G (G g) ≤ G' g := iterate_le_lift_1 hL (n := 2) (by omega) g
  refine ⟨S ∪ Finset.univ.image w ∪ S.image fun f => (aeval w (den f))⁻¹, ⟨?_, ?_⟩, ?_⟩
  · have h1 := Finset.card_union_le (S ∪ Finset.univ.image w) (S.image fun f => (aeval w (den f))⁻¹)
    have h2 := Finset.card_union_le S (Finset.univ.image w)
    have h3 : (Finset.univ.image w).card ≤ g := Finset.card_image_le.trans (by simpa using h_le_7038)
    have h4 : (S.image fun f => (aeval w (den f))⁻¹).card ≤ g := Finset.card_image_le.trans h_finite_53.1
    have h5 := three_mul_le_window hL.1 g
    have abv_100 := h_finite_53.1
    omega
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with (hx | ⟨l, rfl⟩) | ⟨f, hf, rfl⟩
    · exact alg_111 (h_le_7478.trans continuous_matrix_eq) (h_finite_53.2 x hx)
    · exact alg_111 (h_le_7478.trans continuous_matrix_eq) (hwa l)
    · obtain ⟨-, hb, eva_108, -⟩ := hnd f hf
      refine alg_111 differential_eq ((hS.2.1 E (G g) ι).1 w _ (fun l => alg_111 h_le_7478 (hwa l)) ?_)
      exact ⟨1, den f, bounded_of_variable_or_constant _, hb, eva_108, by rw [map_one, mul_inv_cancel₀ eva_108]⟩
  · intro F _ _ z hz f hf
    have h_lt_62 : ∀ l, w l ∈ z.A := fun l => hz _ (by simp)
    have hfA : f ∈ z.A := hz _ (by simp [hf])
    have h_loc_1265 : (aeval w (den f))⁻¹ ∈ z.A := hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf))
    obtain ⟨ha, hb, eva_108, heq⟩ := hnd f hf
    obtain ⟨h_loc_5200, hbv⟩ := place_aeval z h_lt_62 (den f)
    obtain ⟨-, hav⟩ := place_aeval z h_lt_62 (num f)
    have bounded_field_representation_one : z.val (aeval w (den f)) * z.val (aeval w (den f))⁻¹ = 1 := by
      rw [← residue_congr_mul z h_loc_5200 h_loc_1265, mul_inv_cancel₀ eva_108, val_eq_hom_of_mem z z.A.one_mem]
      exact map_one z.φ
    have hne' : aeval (fun l => z.val (w l)) (den f) ≠ 0 := hbv ▸ left_ne_zero_of_mul_eq_one bounded_field_representation_one
    have heq' : aeval (fun l => z.val (w l)) (den f) * z.val f = aeval (fun l => z.val (w l)) (num f) := by
      rw [← hbv, ← hav, ← residue_congr_mul z h_loc_5200 hfA, heq]
    have h_loc_19600 := hQ (G g) F ι (fun l => z.val (w l)) (z.val f) ⟨num f, den f, ha, hb, hne', heq'⟩
    have hsum : 0 ≤ 1 + ∑ l, ht (z.val (w l)) :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun l _ => ht_nonneg_of_number_field _)
    exact h_loc_19600.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast differential_eq) hsum)

end w_arith.V.EffectiveForm_1.Field
