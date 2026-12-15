import P.ResidueBasisLifts_M39371
import P.Place_M37035
import P.BombieriLangHeightConjectureHolds_M88644

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open MvPolynomial w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition

private theorem aeval_option_eq_eval_left {σ S : Type} [CommRing S] (t : σ → S) (x : S)
    (R : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim x t) R = (optionEquivLeft ℤ σ R).eval₂ (aeval t).toRingHom x := by
  have h : (aeval (fun o : Option σ => o.elim x t)).toRingHom =
      (Polynomial.eval₂RingHom (aeval t).toRingHom x).comp
        (optionEquivLeft ℤ σ).toAlgHom.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · rintro (_ | i) <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  simpa using RingHom.congr_fun h R

private theorem option_equiv_partial_derivative {σ : Type} (R : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ σ (pderiv none R) = Polynomial.derivative (optionEquivLeft ℤ σ R) := by
  induction R using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rcases i with _ | i <;>
      simp [Derivation.leibniz, hp, optionEquivLeft_X_none, optionEquivLeft_X_some,
        Polynomial.derivative_mul] <;> ring

private theorem add_two_le_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)

private theorem iterate_le_iterate_of_le_2 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : Monotone fun k => G^[k] b :=
  monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']
    have := add_two_le_window hG (G^[k] b)
    omega

private theorem twice_odd_le_self_pow (a : ℕ) : 2 * (2 * a + 1) ≤ (a + 2) ^ (a + 2) :=
  calc 2 * (2 * a + 1) ≤ (a + 2) ^ 2 := by nlinarith
    _ ≤ (a + 2) ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem number_field_subextension_property_2 : vojta_uniformity_condition := by
  intro scaled_root_bound G G' hlift hsize hgen com_102 s n X F E _ _ _ _ z v over_object h_arg_7522 hint
  obtain ⟨hlo_168, hG'⟩ := hlift
  obtain ⟨hnS, h_mem_715, r, w, extended_function_family, h_loc_18451, hadj⟩ := over_object
  have mono : ∀ {g g' : ℕ} {x : X.K}, g ≤ g' → Alg_102 g X.τ x → Alg_102 g' X.τ x := by
    rintro g g' x hg ⟨H, hH, hb, he⟩
    exact ⟨H, hH, (bombieri_lang_height_conjecture_holds_1 (Option (Fin n)) (Option (Fin n)) g g' H 0).1 hg hb, he⟩
  have tangent_finrank_eq_trdeg_of_adjoin_eq_top : ∀ {e : ℕ}, e ≤ G' s → X.DifferentialCoordinateSystem z e := fun he f hf => h_arg_7522 f (mono he hf)
  set a := G s with ha
  have hsa : s + 2 ≤ a := add_two_le_window hlo_168 s
  have h_le_4758 : 2 * (2 * a + 1) ≤ G a := (twice_odd_le_self_pow a).trans (hlo_168.2 a)
  have integral_extension_eq : G (G (G a)) ≤ G' s := by
    have h := iterate_le_iterate_of_le_2 hlo_168 s (show 4 ≤ 99 by norm_num)
    exact h.trans (hG' s)
  have lift_compatibility_1 : G (G (2 * (2 * a + 1))) ≤ G' s := (hlo_168.1 (hlo_168.1 h_le_4758)).trans integral_extension_eq
  have h_le_2568 : G a ≤ G' s := (hlo_168.1 ((by have := add_two_le_window hlo_168 a; omega : a ≤ G a).trans
    (by have := add_two_le_window hlo_168 (G a); omega))).trans integral_extension_eq
  set S := G (2 * (2 * a + 1)) with hS
  have h_loc_22808 : S ≤ G' s := (by have := add_two_le_window hlo_168 S; omega : S ≤ G S).trans lift_compatibility_1
  have haS : a ≤ S := by have := add_two_le_window hlo_168 (2 * (2 * a + 1)); omega
  let B : FinitelyIndexedField := { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }
  have hτ : ∀ l, Alg_102 2 X.τ (X.τ l) := by
    intro l
    have hL := bombieri_lang_height_conjecture_holds_1 (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X none) (-MvPolynomial.X (some l))
    have hL' := bombieri_lang_height_conjecture_holds_1 (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X (some l)) 0
    refine ⟨MvPolynomial.X none - MvPolynomial.X (some l),
      sub_ne_zero.mpr fun h => by simpa using MvPolynomial.X_injective (σ := Option (Fin n)) (R := ℤ) h, ?_, by simp⟩
    rw [sub_eq_add_neg]
    exact hL.2.2.2.2.2.1 (hL.2.2.1 none) (hL'.2.2.2.2.1 (hL.2.2.1 (some l)))
  have hB1 : ∀ (σ : Type) (g : ℕ), Bounded_1 g (1 : MvPolynomial σ ℤ) := fun σ g => by
    simpa using (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  obtain ⟨y, W, ⟨h_loc_23711, h_loc_10029, h_loc_999, hyg⟩, h_le_6269, uniform_points_of_torsion_orbit_sum⟩ :=
    hgen s X.K n X.τ ⟨X.basis.1, hnS, r, extended_function_family.1, w, extended_function_family.2, h_loc_18451⟩
  choose b hb using fun l => RingHom.mem_range.mp (h_mem_715 l)
  obtain ⟨-, hinv, h_loc_23921⟩ := com_102 S n X E z (by omega) (tangent_finrank_eq_trdeg_of_adjoin_eq_top lift_compatibility_1)
  have h_loc_6122 : ∀ o, Alg_102 S X.τ ((fun o : Option (Fin n) => o.elim y X.τ) o) := by
    rintro (_ | l)
    · exact mono haS uniform_points_of_torsion_orbit_sum
    · exact mono (by omega) (hτ l)
  obtain ⟨exists_mvpolynomial_of_bivariate, nonvanishing_on_closed_ball_of_frequently⟩ := h_loc_23921 (Option (Fin n)) (fun o => o.elim y X.τ) h_loc_6122
  obtain ⟨h_arg_11671, -⟩ := h_loc_23921 (Fin n) X.τ fun l => mono (by omega) (hτ l)
  have h_loc_12311 : (z.val ∘ fun o : Option (Fin n) => o.elim y X.τ) =
      fun o : Option (Fin n) => o.elim (z.val y) (z.val ∘ X.τ) := by
    funext o; cases o <;> rfl
  have hspec : ∀ Q : MvPolynomial (Option (Fin n)) ℤ,
      z.val ((optionEquivLeft ℤ (Fin n) Q).eval₂ (aeval X.τ).toRingHom y) =
        ((optionEquivLeft ℤ (Fin n) Q).map (aeval (z.val ∘ X.τ)).toRingHom).eval (z.val y) := by
    intro Q
    rw [Polynomial.eval_map, ← aeval_option_eq_eval_left, ← aeval_option_eq_eval_left, (exists_mvpolynomial_of_bivariate Q).1, h_loc_12311]
  have h_loc_8439 : z.val 0 = 0 := by
    have h0 : (0 : X.K) ∈ z.A := z.A.zero_mem
    simp only [AbsoluteValueExtensionPoint.val, h0, ↓reduceDIte]
    exact map_zero z.φ
  set R := (optionEquivLeft ℤ (Fin n)).symm W with hR
  have h_loc_13004 : optionEquivLeft ℤ (Fin n) R = W := by simp [hR]
  have h_loc_21501 : optionEquivLeft ℤ (Fin n) (pderiv none R) = W.derivative := by
    rw [option_equiv_partial_derivative, h_loc_13004]
  have h_loc_22355 : Bounded_1 (2 * a + 1) R :=
    (bombieri_lang_height_conjecture_holds_1 (Fin n) (Fin n) a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 R (h_loc_13004 ▸ h_le_6269)
  have h_loc_17968 : Bounded_1 (2 * (2 * a + 1)) (pderiv none R) :=
    (bombieri_lang_height_conjecture_holds_1 (Option (Fin n)) (Fin n) (2 * a + 1) 0 R 0).2.2.2.2.2.2.2.2.1 h_loc_22355 none
  have hd : aeval (fun o : Option (Fin n) => o.elim y X.τ) (pderiv none R) =
      eval_section_at_point X.τ y W.derivative := by
    rw [aeval_option_eq_eval_left, h_loc_21501]; rfl
  have h_loc_17392 : ∀ o, Alg_102 (2 * (2 * a + 1)) X.τ ((fun o : Option (Fin n) => o.elim y X.τ) o) := by
    rintro (_ | l)
    · exact mono (by omega) uniform_points_of_torsion_orbit_sum
    · exact mono (by omega) (hτ l)
  have h_mem_842 : Alg_102 S X.τ (eval_section_at_point X.τ y W.derivative) :=
    (hsize.2.1 B (2 * (2 * a + 1)) (Option (Fin n))).1 _ _ h_loc_17392
      ⟨pderiv none R, 1, h_loc_17968, hB1 _ _, by simp, by rw [hd, map_one, one_mul]⟩
  have h_loc_24385 : Alg_102 S X.τ (eval_section_at_point X.τ y W.derivative)⁻¹ :=
    (hsize.2.1 B (2 * (2 * a + 1)) (Option (Fin n))).1 _ _ h_loc_17392
      ⟨1, pderiv none R, hB1 _ _, h_loc_17968, by rw [hd]; exact h_loc_999, by rw [hd, mul_inv_cancel₀ h_loc_999, map_one]⟩
  obtain ⟨h_arg_10829, h_arg_1303⟩ := hinv _ h_loc_999 h_mem_842
  have h_loc_15804 : v (z.val (eval_section_at_point X.τ y W.derivative)) = 1 := by
    have h1 := hint _ (mono h_loc_22808 h_mem_842)
    have h2 := hint _ (mono h_loc_22808 h_loc_24385)
    rw [h_arg_1303, map_inv₀] at h2
    exact le_antisymm h1 ((inv_le_one₀ (NumberField.FinitePlace.pos_iff.mpr h_arg_10829)).mp h2)
  have hcoeff : ∀ i, (W.map (aeval (z.val ∘ X.τ)).toRingHom).coeff i ∈ IntermediateField.adjoin F (∅ : Set E) ∧
      v ((W.map (aeval (z.val ∘ X.τ)).toRingHom).coeff i) ≤ 1 := by
    intro i
    rw [Polynomial.coeff_map]
    refine ⟨?_, ?_⟩
    · have h_loc_21296 : z.val ∘ X.τ = algebraMap F E ∘ b := funext fun l => (hb l).symm
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [h_loc_21296, MvPolynomial.aeval_algebraMap_apply]
      exact IntermediateField.algebraMap_mem _ _
    · have hc : Alg_102 (G a) X.τ (aeval X.τ (W.coeff i)) :=
        (hsize.2.1 B a (Fin n)).1 _ _ (fun l => mono (by omega) (hτ l))
          ⟨W.coeff i, 1, h_le_6269.2 i, hB1 _ _, by simp, by simp⟩
      have := hint _ (mono h_le_2568 hc)
      simpa [(h_arg_11671 (W.coeff i)).1] using this
  have heval : (W.map (aeval (z.val ∘ X.τ)).toRingHom).eval (z.val y) = 0 := by
    rw [← h_loc_13004, ← hspec R, h_loc_13004]
    exact (congrArg z.val h_loc_10029).trans h_loc_8439
  have hderiv : v ((W.map (aeval (z.val ∘ X.τ)).toRingHom).derivative.eval (z.val y)) = 1 := by
    rw [Polynomial.derivative_map, ← h_loc_21501, ← hspec, h_loc_21501]
    exact h_loc_15804
  have h_loc_4292 : adjoin_values_realized_in_base F v (∅ : Set E) := by
    intro x hx
    rw [IntermediateField.adjoin_empty] at hx
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hx
    exact ⟨c, rfl⟩
  have h_mem_2400 := scaled_root_bound F E v ∅ (z.val y) _ h_loc_4292 (h_loc_23711.map _) hcoeff heval hderiv
  rw [LawfulSingleton.insert_empty_eq] at h_mem_2400
  have htop : IntermediateField.adjoin F {z.val y} = ⊤ := by
    rw [eq_top_iff, ← hadj, IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    have hmem := nonvanishing_on_closed_ball_of_frequently (by simp; omega) (w j) (by rw [hyg]; trivial) (mono (by omega) (extended_function_family.2 j))
    refine (Subfield.closure_le (t := (IntermediateField.adjoin F {z.val y}).toSubfield)).mpr ?_ hmem
    rintro _ ⟨(_ | l), rfl⟩
    · exact IntermediateField.subset_adjoin F _ rfl
    · show z.val (X.τ l) ∈ _
      rw [← hb l]
      exact IntermediateField.algebraMap_mem _ (b l)
  intro x _
  exact h_mem_2400 x (htop ▸ trivial)

end w_arith.PolynomialLinearAlgebra_1.Cone
