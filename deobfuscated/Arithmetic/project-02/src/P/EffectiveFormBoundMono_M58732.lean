import P.ResidueBasisLifts_M39371
import P.Place_M37035
import P.BombieriLangHeightConjectureHolds_M88644

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open MvPolynomial NumberField Module w_arith.V.EffectiveForm_1

private theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem exceptional_mono_1 {σ K : Type} [CommRing K] {t : σ → K} {g g' : ℕ} (h : g ≤ g')
    (ht : Exceptional_1 g t) : Exceptional_1 g' t := by
  obtain ⟨H, h0, hb, wed_100⟩ := ht
  exact ⟨H, h0, effective_form_bound_mono h hb, wed_100⟩

private theorem alg_111 {σ K : Type} [CommRing K] {y : σ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x :=
  exceptional_mono_1 h hx

private theorem aev_103 {σ A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (y : σ → A)
    (P : MvPolynomial σ ℤ) : aeval (ρ ∘ y) P = ρ (aeval y P) :=
  (comp_aeval_apply y ρ.toIntAlgHom P).symm

private theorem alg_108 {σ A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) {y : σ → A} {x : A} {g : ℕ}
    (hx : Alg_102 g y x) : Alg_102 g (ρ ∘ y) (ρ x) := by
  obtain ⟨H, h0, hb, wed_100⟩ := hx
  refine ⟨H, h0, hb, ?_⟩
  have : (fun o : Option σ => o.elim (ρ x) (ρ ∘ y)) = ρ ∘ fun o : Option σ => o.elim x y := by
    funext o; cases o <;> rfl
  rw [this, aev_103, wed_100, map_zero]

private theorem degree_coeff_bound_variable {σ : Type} (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ 1 1 0 0).2.2.1 i

private theorem bounded_var_pow {σ : Type} (i : σ) (k : ℕ) : Bounded_1 k (X i ^ k : MvPolynomial σ ℤ) := by
  simpa using (bombieri_lang_height_conjecture_holds_1 σ σ 1 1 (X i) 0).2.2.2.2.2.2.2.1 (degree_coeff_bound_variable i) k

private theorem polynomial_root_size_bound {σ L : Type} [CommRing L] {y : σ → L} {x : L} {g k : ℕ} (hk : 0 < k)
    (hx : Alg_102 g y (x ^ k)) : Alg_102 (g + g * k) y x := by
  obtain ⟨H, h0, hb, wed_100⟩ := hx
  let f : Option σ → MvPolynomial (Option σ) ℤ := fun o => o.elim (X none ^ k) fun l => X (some l)
  have hind : AlgebraicIndependent ℤ f := by
    have hX := MvPolynomial.algebraicIndependent_X (Option σ) ℤ
    have hX' : (MvPolynomial.X : Option σ → MvPolynomial (Option σ) ℤ) =
        fun o => o.elim (X none) fun l => X (some l) := by
      funext o; cases o <;> rfl
    rw [hX', AlgebraicIndependent.option_iff] at hX
    exact AlgebraicIndependent.option_iff.2 ⟨hX.1, hX.2.pow hk⟩
  refine ⟨aeval f H, ?_, ?_, ?_⟩
  · intro h
    apply h0
    exact (algebraicIndependent_iff_injective_aeval.1 hind) (h.trans (map_zero _).symm)
  · refine (bombieri_lang_height_conjecture_holds_1 _ _ g k H H).2.2.2.2.2.2.2.2.2.2.2.1 hb f ?_
    intro o
    cases o
    · simpa [f] using bounded_var_pow (σ := Option σ) none k
    · exact effective_form_bound_mono hk (degree_coeff_bound_variable _)
  · change aeval _ (bind₁ f H) = 0
    rw [aeval_bind₁]
    convert wed_100 using 3
    funext o
    cases o <;> simp [f]

private theorem add_two_le_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)

private theorem growth_iterate_monotone {G : ℕ → ℕ} (hG : Num_100 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  induction j, hij using Nat.le_induction with
  | base => exact hG.1.iterate i hb
  | succ j _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((add_two_le_window hG _).trans' (by omega))

private theorem le_lift_of_le_iterate {G G' : ℕ → ℕ} (hL : Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) :
    x ≤ G' b :=
  (hx.trans (growth_iterate_monotone hL.1 hi le_rfl)).trans (hL.2 b)

private theorem bounded_var_sub_one {σ : Type} (i : σ) : Bounded_1 2 (X i - 1 : MvPolynomial σ ℤ) := by
  have h := (bombieri_lang_height_conjecture_holds_1 σ σ 1 1 (X i) (C (-1))).2.2.2.2.2.1 (degree_coeff_bound_variable i)
    ((bombieri_lang_height_conjecture_holds_1 σ σ 1 1 0 0).2.2.2.1 (-1) (by norm_num))
  simpa [sub_eq_add_neg] using h

private theorem zero_alg_of_size {σ K : Type} [CommRing K] {y : σ → K} {g : ℕ} (hg : 1 ≤ g) : Alg_102 g y 0 := by
  refine ⟨X none, fun h => ?_, effective_form_bound_mono hg (degree_coeff_bound_variable none), by simp⟩
  simpa using congrArg (eval fun _ => (1 : ℤ)) h

private theorem alg_103 {σ K : Type} [CommRing K] {y : σ → K} {g : ℕ} (hg : 2 ≤ g) : Alg_102 g y 1 := by
  refine ⟨X none - 1, fun h => ?_, effective_form_bound_mono hg (bounded_var_sub_one none), by simp⟩
  simpa using congrArg (eval fun _ => (0 : ℤ)) h

private theorem exists_number_field_tower (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [IsGalois F E] (c : F) {k : ℕ} (hk : 0 < k) :
    ∃ (E₁ : Type) (_ : Field E₁) (_ : NumberField E₁) (_ : Algebra F E₁) (_ : Algebra E E₁)
      (_ : IsScalarTower F E E₁) (_ : IsGalois F E₁) (ν : E₁), ν ^ k = algebraMap F E₁ c := by
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  obtain ⟨p, hps, hp⟩ := IsGalois.is_separable_splitting_field F E
  have := hp
  let q : Polynomial F := p * (Polynomial.X ^ k - Polynomial.C c)
  have hr : Polynomial.X ^ k - Polynomial.C c ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hk c
  have hq : q ≠ 0 := mul_ne_zero hps.ne_zero hr
  let E₁ := q.SplittingField
  have hsq := Polynomial.SplittingField.splits q
  have hq' : Polynomial.map (algebraMap F E₁) q ≠ 0 := Polynomial.map_ne_zero hq
  have commuting_matrix_polynomial_relation : (Polynomial.map (algebraMap F E₁) p).Splits :=
    hsq.of_dvd hq' (Polynomial.map_dvd _ (dvd_mul_right _ _))
  have hsr : (Polynomial.map (algebraMap F E₁) (Polynomial.X ^ k - Polynomial.C c)).Splits :=
    hsq.of_dvd hq' (Polynomial.map_dvd _ (dvd_mul_left _ _))
  have exists_weighted_homogeneous_monic_relation : (Polynomial.map (algebraMap F E₁) (Polynomial.X ^ k - Polynomial.C c)).degree ≠ 0 := by
    rw [Polynomial.degree_map, Polynomial.degree_X_pow_sub_C hk]
    exact_mod_cast hk.ne'
  obtain ⟨ν, hν⟩ := hsr.exists_eval_eq_zero exists_weighted_homogeneous_monic_relation
  let φ : E →ₐ[F] E₁ := Polynomial.IsSplittingField.lift E p commuting_matrix_polynomial_relation
  let _ : Algebra E E₁ := φ.toRingHom.toAlgebra
  have : NumberField E₁ := NumberField.of_module_finite F E₁
  have : Algebra.IsSeparable F E₁ := Algebra.IsSeparable.of_integral F E₁
  refine ⟨E₁, inferInstance, inferInstance, inferInstance, inferInstance, IsScalarTower.of_algHom φ, {}, ν, ?_⟩
  simpa [sub_eq_zero] using hν

namespace Mie_100
variable {G : ℕ → ℕ} {n : ℕ} (X : Mie_100 n)

private theorem point_growth_bound {g : ℕ} (hg : 2 ≤ g) (l : Fin n) : Alg_102 g X.τ (X.τ l) := by
  refine ⟨MvPolynomial.X none - MvPolynomial.X (some l), fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun o : Option (Fin n) => o.elim (1 : ℤ) fun _ => 0) h
    simp at this
  · rw [sub_eq_add_neg]
    exact effective_form_bound_mono hg ((bombieri_lang_height_conjecture_holds_1 (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X none) (-MvPolynomial.X (some l))).2.2.2.2.2.1
      (degree_coeff_bound_variable _) ((bombieri_lang_height_conjecture_holds_1 _ (Option (Fin n)) 1 1 (MvPolynomial.X (some l)) 0).2.2.2.2.1 (degree_coeff_bound_variable _)))

private theorem bounded_aeval_of_integrality (hV : ded_100 G) {E : Type} [Field E] (z : AbsoluteValueExtensionPoint X.K E) {S : ℕ}
    (hnS : n ≤ S) (hgen : X.DifferentialCoordinateSystem z (G S)) {ι : Type} [Fintype ι] (w : ι → X.K) (hw : ∀ i, Alg_102 S X.τ (w i))
    (P : MvPolynomial ι ℤ) (hP : Bounded_1 S P) (h0 : aeval (z.val ∘ w) P = 0) : aeval w P = 0 :=
  (((hV S n X E z hnS hgen).2.2 ι w hw).1 P).2 hP h0

private theorem residue_basis_lifts_transfer (hV : ded_100 G) {E : Type} [Field E] (z : AbsoluteValueExtensionPoint X.K E) {σ S : ℕ} (hnS : n ≤ S)
    (h_loc_10511 : σ ≤ S) (h2 : 2 ≤ S) (hgen : X.DifferentialCoordinateSystem z (G S)) (hL : X.ResidueBasisLifts z.val S) : X.ResidueBasisLifts z.val σ := by
  intro L _ ρ y hy
  obtain ⟨a, ha, h_subset_79⟩ := hL L ρ y (alg_111 h_loc_10511 hy)
  refine ⟨a, ?_, h_subset_79⟩
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_mem_1209⟩ := hy
  refine ⟨H, h_ne_zero_173, h_loc_24104, ?_⟩
  have hw : ∀ o : Option (Fin n), Alg_102 S X.τ (o.elim a X.τ) := by
    intro o; cases o
    · exact ha
    · exact X.point_growth_bound h2 _
  refine X.bounded_aeval_of_integrality hV z hnS hgen _ hw H (effective_form_bound_mono h_loc_10511 h_loc_24104) ?_
  apply ρ.injective
  rw [← aev_103, map_zero, ← h_mem_1209]
  congr 2
  funext o; cases o
  · exact h_subset_79
  · rfl

end Mie_100

namespace System
variable (Q : System)

private theorem map_coordinate_pow {A B : Type} [Field A] [Field B] (ρ : A →+* B) (y : Fin Q.N → A) (p : Fin Q.N) :
    Q.pow (ρ ∘ y) p = ρ (Q.pow y p) := by
  unfold System.pow; split_ifs <;> simp

private theorem differential_generic_point_of_map {A B : Type} [Field A] [Field B] (ρ : A →+* B) (y : Fin Q.N → A)
    (h : Q.DifferentialGenericPoint (ρ ∘ y)) : Q.DifferentialGenericPoint y := by
  obtain ⟨h1, l, h2⟩ := h
  refine ⟨fun i => ρ.injective ?_, l, fun h0 => h2 ?_⟩
  · rw [← aev_103, h1, map_zero]
  · rw [aev_103, h0, map_zero]

private theorem polynomial_size_bounds_mono_2 {s s' : ℕ} (h : s ≤ s') (hs : Q.Pol_100 s) : Q.Pol_100 s' :=
  ⟨hs.1.trans h, fun i => ⟨effective_form_bound_mono h (hs.2 i).1, fun S => ⟨effective_form_bound_mono h ((hs.2 i).2 S).1,
    effective_form_bound_mono h ((hs.2 i).2 S).2⟩⟩⟩

end System

private theorem Mie_100.differential_coordinate_criterion {n : ℕ} {X : Mie_100 n} {E : Type} [Field E] {z : AbsoluteValueExtensionPoint X.K E} {e e' : ℕ} (h : e' ≤ e)
    (hz : X.DifferentialCoordinateSystem z e) : X.DifferentialCoordinateSystem z e' :=
  fun f hf => hz f (alg_111 h hf)

theorem defined_over_subfield : is_defined_over_subfield := by
  intro h_loc_8485 G G' hL _ hV h_loc_23403 h_arg_8070 s e n Q F _ _ x p₀ T hQs h_loc_23428 hx hwt hx0 hns lie_weight_generator h_loc_16384 hsize
  have hG := hL.1
  set t : Fin n → F := fun l => Q.pow x (T l) / Q.pow x p₀
  obtain ⟨s₁, hs₁, h_arg_1237, h_loc_17562⟩ := h_arg_8070 (G s)
  have hsG : s + 2 ≤ G s := add_two_le_window hG s
  have hW : 0 < Q.W := h_loc_23428.weights.1
  have h_ne_zero_245 : 2 * Q.N + Q.W ≤ s := by have := hQs.1; omega
  have h2 : G s ≤ G^[2] s := hG.1 (by omega)
  have h_le_6389 : s₁ ≤ G^[2] s := h_arg_1237
  have h_le_5206 : s₁ ≤ G^[3] e := h_le_6389.trans (growth_iterate_monotone hG (i := 2) (j := 3) (by norm_num) lie_weight_generator)
  have h_le_3018 : G s₁ ≤ G^[3] s := hG.1 h_arg_1237
  have h_le_604 : G s₁ ≤ G^[3] e := h_le_3018.trans (growth_iterate_monotone hG le_rfl lie_weight_generator)
  have h_le_1067 : G s₁ ≤ G' s := le_lift_of_le_iterate hL h_le_3018 (by norm_num)
  have h_le_4698 : s₁ ≤ G' s := le_lift_of_le_iterate hL h_le_6389 (by norm_num)
  have h_loc_23502 : ¬ Exceptional_1 (G (G^[3] e)) t := fun h =>
    h_loc_16384 (exceptional_mono_1 (le_lift_of_le_iterate hL (i := 4) (Function.iterate_succ_apply' G 3 e).symm.le (by norm_num)) h)
  obtain ⟨X, E, _, _, _, z, h_loc_22745, hrank, h_loc_24236, h_loc_8050, hτ, h_arg_11109, h_loc_2390⟩ :=
    h_loc_23403 s₁ (G^[3] e) n F t (by omega) h_le_5206 h_loc_23502
  have := h_loc_22745
  have hw₀ : 0 < (Q.wt p₀).toNat := by omega
  obtain ⟨E₁, _, _, _, _, _, _, ν, hν⟩ := exists_number_field_tower F E (x p₀) hw₀
  have h_ne_zero_357 : algebraMap F E₁ (x p₀) ≠ 0 := (map_ne_zero _).2 hx0
  have h_loc_5653 : ν ≠ 0 := by
    rintro rfl
    rw [zero_pow hw₀.ne'] at hν
    exact h_ne_zero_357 hν.symm
  set x₁ : Fin Q.N → E₁ := Q.eval_weighted_homogeneous_scale ν⁻¹ (algebraMap F E₁ ∘ x) with hx₁
  obtain ⟨h_arg_1580, h_loc_19456, -⟩ := h_loc_8485 Q F E₁ (algebraMap F E₁) x ν⁻¹ h_loc_23428 hx (inv_ne_zero h_loc_5653)
  have h_loc_14604 : x₁ p₀ = 1 := by
    simp only [hx₁, System.eval_weighted_homogeneous_scale, Function.comp]
    rw [← Int.toNat_of_nonneg hwt.le, zpow_natCast, inv_pow, hν, inv_mul_cancel₀ h_ne_zero_357]
  have h_le_2078 : ν⁻¹ ^ Q.W * algebraMap F E₁ (Q.pow x p₀) = 1 := by
    have h1 : Q.pow x₁ p₀ = 1 := by
      unfold System.pow
      simp only [hwt, ↓reduceIte, h_loc_14604, one_pow]
    rw [← h_loc_19456 p₀]
    exact h1
  have h_loc_16588 : ∀ p, Q.pow x₁ p = algebraMap F E₁ (Q.pow x p / Q.pow x p₀) := by
    intro p
    have eva_108 : algebraMap F E₁ (Q.pow x p₀) ≠ 0 := fun h => by
      rw [h, mul_zero] at h_le_2078
      exact zero_ne_one h_le_2078
    rw [h_loc_19456 p, map_div₀, eq_div_iff eva_108]
    linear_combination (algebraMap F E₁ (Q.pow x p)) * h_le_2078
  have h_loc_23429 : algebraMap E E₁ ∘ z.val ∘ X.τ = algebraMap F E₁ ∘ t := by
    rw [hτ]
    funext l
    simp [IsScalarTower.algebraMap_apply F E E₁]
  have hss : s + s * s ≤ G s := by
    have h1 := hG.2 s
    have h3 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have h_loc_17261 : ∀ p, Alg_102 (G s) (algebraMap E E₁ ∘ z.val ∘ X.τ) (x₁ p) := by
    intro p
    rw [h_loc_23429]
    by_cases hp : 0 < Q.wt p
    · have hdvd : Q.wt p ≤ (Q.W : ℤ) := Int.le_of_dvd (by exact_mod_cast hW) (h_loc_23428.weights.2.1 p hp.ne')
      have hk : 0 < Q.W / (Q.wt p).toNat := Nat.div_pos (by omega) (by omega)
      have h_loc_1877 : Q.W / (Q.wt p).toNat ≤ Q.W := Nat.div_le_self _ _
      have scaled_root_bound : x₁ p ^ (Q.W / (Q.wt p).toNat) = algebraMap F E₁ (Q.pow x p / Q.pow x p₀) := by
        rw [← h_loc_16588 p]
        unfold System.pow
        simp only [hp, ↓reduceIte]
      have h := polynomial_root_size_bound hk (scaled_root_bound ▸ alg_108 (algebraMap F E₁) (hsize p))
      refine alg_111 ?_ h
      have : s * (Q.W / (Q.wt p).toNat) ≤ s * s := Nat.mul_le_mul_left _ (by omega)
      omega
    · rcases (h_loc_23428.point F x hx).2.1 p (not_lt.1 hp) with h0 | ⟨hw0, h1⟩
      · have : x₁ p = 0 := by simp [hx₁, System.eval_weighted_homogeneous_scale, h0]
        rw [this]
        exact zero_alg_of_size (by      omega)
      · have : x₁ p = 1 := by simp [hx₁, System.eval_weighted_homogeneous_scale, h1, hw0]
        rw [this]
        exact alg_103 (by      omega)
  have h_loc_14384 : X.DifferentialCoordinateSystem z (G s₁) := Mie_100.differential_coordinate_criterion h_le_604 h_loc_8050
  have h_loc_11943 := X.residue_basis_lifts_transfer hV z (σ := G s) (S := s₁) (by omega) hs₁.le (by omega) h_loc_14384 h_loc_2390
  choose x' h_loc_640 h_arg_4584 using fun p => h_loc_11943 E₁ (algebraMap E E₁) (x₁ p) (h_loc_17261 p)
  have h_loc_172 : algebraMap E E₁ ∘ z.val ∘ x' = x₁ := funext h_arg_4584
  have h_loc_7019 : Q.DifferentialGenericPoint (z.val ∘ x') := Q.differential_generic_point_of_map (algebraMap E E₁) _ (by rw [h_loc_172]; exact h_arg_1580)
  have map_product_le_add_degree_1 : X.Inv_100 (G s) x' := ⟨by omega, h_loc_640⟩
  obtain ⟨h_loc_11712, h_arg_1120, h_arg_13618, hcard, hfo, h_arg_12142⟩ := h_loc_17562 n Q X E z x' (Q.polynomial_size_bounds_mono_2 (by omega) hQs) h_loc_23428
    (by omega) map_product_le_add_degree_1 (Mie_100.differential_coordinate_criterion (growth_iterate_monotone hG (i := 2) (j := 3) (by norm_num) lie_weight_generator) h_loc_8050) h_arg_11109 h_loc_2390 h_loc_7019
  have h_loc_23872 : ∀ p, Alg_102 s₁ X.τ (x' p) := fun p => alg_111 hs₁.le (h_loc_640 p)
  have h_loc_12192 : x' p₀ = 1 := by
    have wed_100 : z.val (x' p₀) = 1 := (algebraMap E E₁).injective (by rw [map_one]; exact (h_arg_4584 p₀).trans h_loc_14604)
    have h := X.bounded_aeval_of_integrality hV z (S := s₁) (by omega) h_loc_14384 x' h_loc_23872 (MvPolynomial.X p₀ - 1)
      (effective_form_bound_mono (by omega) (bounded_var_sub_one p₀)) (by simp [wed_100])
    simpa [sub_eq_zero] using h
  have h_loc_8249 : ∀ l, Q.pow x' (T l) = X.τ l := by
    intro l
    let w : Fin Q.N ⊕ Fin n → X.K := Sum.elim x' X.τ
    let A : MvPolynomial (Fin Q.N ⊕ Fin n) ℤ :=
      if 0 < Q.wt (T l) then MvPolynomial.X (Sum.inl (T l)) ^ (Q.W / (Q.wt (T l)).toNat) else 0
    have h_loc_2631 : ∀ (K : Type) [Field K] (v : Fin Q.N ⊕ Fin n → K),
        aeval v (A - MvPolynomial.X (Sum.inr l)) = Q.pow (v ∘ Sum.inl) (T l) - v (Sum.inr l) := by
      intro K _ v
      simp only [A, System.pow]
      split_ifs <;> simp
    have h_loc_14079 : ∀ i, Alg_102 s₁ X.τ (w i) := by
      rintro (p | l)
      exacts [h_loc_23872 p, X.point_growth_bound (by omega) l]
    have hA : Bounded_1 s A := by
      simp only [A]
      split_ifs
      · exact effective_form_bound_mono (le_trans (Nat.div_le_self _ _) (by omega)) (bounded_var_pow _ _)
      · exact (bombieri_lang_height_conjecture_holds_1 (Fin Q.N ⊕ Fin n) (Fin Q.N ⊕ Fin n) s s 0 0).2.1
    have hPb : Bounded_1 s₁ (A - MvPolynomial.X (Sum.inr l)) := by
      rw [sub_eq_add_neg]
      refine effective_form_bound_mono (g := s + 1) (by omega) ((bombieri_lang_height_conjecture_holds_1 _ (Fin Q.N ⊕ Fin n) s s A (-MvPolynomial.X (Sum.inr l))).2.2.2.2.2.1 hA ?_)
      exact (bombieri_lang_height_conjecture_holds_1 _ (Fin Q.N ⊕ Fin n) s s (MvPolynomial.X (Sum.inr l)) 0).2.2.2.2.1
        (effective_form_bound_mono (by omega) (degree_coeff_bound_variable _))
    have h := X.bounded_aeval_of_integrality hV z (by omega) h_loc_14384 w h_loc_14079 _ hPb ?_
    · rw [h_loc_2631] at h
      simpa [w, sub_eq_zero] using h
    · rw [h_loc_2631]
      apply (algebraMap E E₁).injective
      rw [map_sub, map_zero, ← Q.map_coordinate_pow, sub_eq_zero]
      have h1 : algebraMap E E₁ ∘ (z.val ∘ w) ∘ Sum.inl = x₁ := by rw [← h_loc_172]; rfl
      have h2 := congrFun h_loc_23429 l
      simp only [Function.comp_apply] at h2
      rw [h1, h_loc_16588]
      exact h2.symm
  refine ⟨X, E, inferInstance, inferInstance, inferInstance, z, x', h_loc_22745, hrank.trans h_le_1067, ?_,
    Mie_100.differential_coordinate_criterion (show e ≤ G^[3] e from growth_iterate_monotone hG (i := 0) (by norm_num) le_rfl) h_loc_8050, ?_, ?_, hfo⟩
  · obtain ⟨h1, h2, r, w, ⟨hr, hw⟩, h3, h4⟩ := h_loc_24236
    exact ⟨h1.trans h_le_1067, h2, r, w, ⟨hr.trans h_le_1067, fun i => alg_111 h_le_1067 (hw i)⟩, h3, h4⟩
  · obtain ⟨-, -, r, w, ⟨hr, hw⟩, h3, -⟩ := h_loc_24236
    refine ⟨Q.polynomial_size_bounds_mono_2 (le_lift_of_le_iterate hL (i := 0) le_rfl (by norm_num)) hQs,
      ⟨X.basis.1, by omega, r, hr.trans h_le_1067, w, fun i => alg_111 h_le_1067 (hw i), h3⟩,
      ⟨h_loc_11712, h_arg_1120, hcard.trans (by exact_mod_cast (le_lift_of_le_iterate hL (i := 2) le_rfl (by norm_num))), ⟨p₀, hwt, h_loc_12192⟩,
        fun l => ⟨T l, h_loc_8249 l⟩⟩, fun w hw => ?_⟩
    obtain ⟨⟨hr', hw'⟩, hd⟩ := h_arg_12142 w hw
    refine ⟨⟨hr'.trans h_le_4698, fun i => alg_111 h_le_4698 (hw' i)⟩, fun p hp => ?_⟩
    obtain ⟨a, ha, ha'⟩ := hd p hp
    exact ⟨a, alg_111 h_le_4698 ha, ha'⟩
  · refine ⟨h_loc_7019, h_arg_13618, E₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, ν, h_loc_5653, ?_⟩
    rw [h_loc_172]
    funext p
    simp only [hx₁, System.eval_weighted_homogeneous_scale, Function.comp_apply]
    rw [← mul_assoc, ← mul_zpow, mul_inv_cancel₀ h_loc_5653, one_zpow, one_mul]

end w_arith.PolynomialLinearAlgebra_1.Cone
