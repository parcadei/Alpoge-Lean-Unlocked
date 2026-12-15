import P.ResidueBasisLifts_M39371
import P.Place_M37035
import P.BombieriLangHeightConjectureHolds_M88644

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open MvPolynomial w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition

section
variable {n : ℕ} {G : ℕ → ℕ}

private lemma add_two_le_window (hg : Num_100 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (hg.2 b)

private lemma maj_100 (hg : Num_100 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (hg.1.iterate i hb).trans (monotone_nat_of_le_succ (f := fun k => G^[k] b') (fun k => by
    simp only [Function.iterate_succ_apply']
    exact (Nat.le_add_right _ 2).trans (add_two_le_window hg _)) hij)

private lemma apply_le_iterate_succ_2 (hg : Num_100 G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hg.1 hx

private lemma iterate_bounds_add_mul_pow_2 (hg : Num_100 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set m := G^[i] b
  have h2 : (m + 2) ^ 2 ≤ G m := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hg.2 m)
  refine ⟨le_trans ?_ h2, le_trans ?_ h2, ((Nat.pow_le_pow_left (hx.trans (by omega)) y).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (hg.2 m)⟩
  · nlinarith
  · nlinarith [Nat.mul_le_mul hx hy]

private lemma effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 h hP

private lemma bounded_neg {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) : Bounded_1 g (-P) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P P).2.2.2.2.1 h

private lemma bounded_add_2 {σ : Type} {g : ℕ} {P P' : MvPolynomial σ ℤ} (h : Bounded_1 g P) (h' : Bounded_1 g P') :
    Bounded_1 (g + 1) (P + P') :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P P').2.2.2.2.2.1 h h'

private lemma degree_coeff_bound_variable {σ : Type} (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ 1 1 0 0).2.2.1 i

private lemma bounded_pow_1 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) (k : ℕ) :
    Bounded_1 (k * g) (P ^ k) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P P).2.2.2.2.2.2.2.1 h k

private lemma bounded_pderiv_3 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) (i : σ) :
    Bounded_1 (2 * g) (pderiv i P) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P P).2.2.2.2.2.2.2.2.1 h i

private lemma degree_height_aeval_le {σ τ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, Bounded_1 g' (f i)) : Bounded_1 (g + g * g') (aeval f P) :=
  (bombieri_lang_height_conjecture_holds_1 σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 h f hf

private lemma alg_111 {ι K : Type} [CommRing K] {g g' : ℕ} {y : ι → K} {u : K} (h : g ≤ g')
    (hu : Alg_102 g y u) : Alg_102 g' y u :=
  let ⟨H, hH, hb, hz⟩ := hu
  ⟨H, hH, effective_form_bound_mono h hb, hz⟩

private lemma alg_106 {ι K : Type} [CommRing K] (y : ι → K) (l : ι) : Alg_102 2 y (y l) := by
  refine ⟨X none + -X (some l), fun h => ?_, bounded_add_2 (degree_coeff_bound_variable none) (bounded_neg (degree_coeff_bound_variable (some l))), ?_⟩
  · have := congrArg (eval fun o : Option ι => if o = none then (1 : ℤ) else 0) h
    simp at this
  · simp

private lemma differential_coordinate_criterion {X : Mie_100 n} {E : Type} [Field E] {z : AbsoluteValueExtensionPoint X.K E} {e e' : ℕ} (h : e ≤ e')
    (hz : X.DifferentialCoordinateSystem z e') : X.DifferentialCoordinateSystem z e :=
  fun f hf => hz f (alg_111 h hf)

private lemma weighted_absolute_value_extension_val_zero {K E : Type} [Field K] [Field E] (z : AbsoluteValueExtensionPoint K E) : z.val 0 = 0 := by
  unfold AbsoluteValueExtensionPoint.val
  split_ifs with h
  · exact map_zero z.φ
  · exact absurd z.A.zero_mem h

private lemma polynomial_size_bounds_mono_2 {Q : System} {s s' : ℕ} (h : s ≤ s') (hQ : Q.Pol_100 s) : Q.Pol_100 s' :=
  ⟨hQ.1.trans h, fun i => ⟨effective_form_bound_mono h (hQ.2 i).1,
    fun S => ⟨effective_form_bound_mono h ((hQ.2 i).2 S).1, effective_form_bound_mono h ((hQ.2 i).2 S).2⟩⟩⟩

private lemma map_aeval_int {K M σ : Type} [CommRing K] [CommRing M] (ρ : K →+* M) (u : σ → K)
    (P : MvPolynomial σ ℤ) : ρ (aeval u P) = aeval (ρ ∘ u) P :=
  comp_aeval_apply u ρ.toIntAlgHom P

private lemma option_elim_comp {K M : Type} (θ : K → M) (u : K) (t : Fin n → K) :
    (fun o : Option (Fin n) => o.elim (θ u) (θ ∘ t)) = θ ∘ fun o => o.elim u t := by
  funext o
  cases o <;> rfl

private def Mie_100.reconstruction_field (X : Mie_100 n) : FinitelyIndexedField where
  K := X.K
  τ := Fin n
  y := X.τ
  indep := X.basis.1

private lemma polynomial_relation_map {K M : Type} [Field K] [Field M] {Q : System} (ρ : K →+* M) {x : Fin Q.N → K}
    (h : Q.DifferentialGenericPoint x) : Q.DifferentialGenericPoint (ρ ∘ x) := by
  obtain ⟨h0, l, hl⟩ := h
  exact ⟨fun i => by rw [← map_aeval_int, h0 i, map_zero], l, by rw [← map_aeval_int]; exact (map_ne_zero ρ).2 hl⟩

private lemma eval_option_specialization_1 {K M : Type} [Field K] [Field M] (ρ : K →+* M) {u : K} {t : Fin n → K}
    {P : MvPolynomial (Option (Fin n)) ℤ} (h0 : aeval (fun o : Option (Fin n) => o.elim u t) P = 0)
    (h1 : aeval (fun o : Option (Fin n) => o.elim u t) (pderiv none P) ≠ 0) :
    aeval (fun o : Option (Fin n) => o.elim (ρ u) (ρ ∘ t)) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (ρ u) (ρ ∘ t)) (pderiv none P) ≠ 0 := by
  rw [option_elim_comp, ← map_aeval_int, ← map_aeval_int, h0, map_zero]
  exact ⟨rfl, (map_ne_zero ρ).2 h1⟩

private lemma place_aeval (hV : ded_100 G) {X : Mie_100 n} {E : Type} [Field E] {z : AbsoluteValueExtensionPoint X.K E} {g : ℕ} (hn : n ≤ g)
    (hz : X.DifferentialCoordinateSystem z (G g)) {ι : Type} [Fintype ι] {w : ι → X.K} (hw : ∀ i, Alg_102 g X.τ (w i))
    (p : MvPolynomial ι ℤ) :
    z.val (aeval w p) = aeval (z.val ∘ w) p ∧ (Bounded_1 g p → aeval (z.val ∘ w) p = 0 → aeval w p = 0) :=
  ((hV g n X E z hn hz).2.2 ι w hw).1 p

private lemma algebraic_size_evaluation_bound (hV : ded_100 G) {X : Mie_100 n} {E : Type} [Field E] {z : AbsoluteValueExtensionPoint X.K E} {g : ℕ}
    (hn : n ≤ 2 * g) (h2 : 2 ≤ 2 * g) (hz : X.DifferentialCoordinateSystem z (G (2 * g))) {u : X.K} (hu : Alg_102 (2 * g) X.τ u)
    {P : MvPolynomial (Option (Fin n)) ℤ} (hP : Bounded_1 g P)
    (h0 : aeval (fun o : Option (Fin n) => o.elim u X.τ) P = 0)
    (h1 : aeval (fun o : Option (Fin n) => o.elim u X.τ) (pderiv none P) ≠ 0) :
    aeval (fun o : Option (Fin n) => o.elim (z.val u) (z.val ∘ X.τ)) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (z.val u) (z.val ∘ X.τ)) (pderiv none P) ≠ 0 := by
  have hw : ∀ o : Option (Fin n), Alg_102 (2 * g) X.τ (o.elim u X.τ) := by
    rintro (_ | l)
    · exact hu
    · exact alg_111 h2 (alg_106 X.τ l)
  rw [option_elim_comp]
  refine ⟨by rw [← (place_aeval hV hn hz hw P).1, h0, weighted_absolute_value_extension_val_zero], fun h => h1 ?_⟩
  exact (place_aeval hV hn hz hw _).2 (bounded_pderiv_3 hP none) h

private lemma generic_point_transfer (hS : alg_size_bound_of_pair_compatibility G) {Q : System} {X : Mie_100 n} {M : Type} [Field M]
    [CharZero M] (θ : X.K → M) (x : Fin Q.N → X.K) {g s₁ : ℕ} (hQ : Q.Pol_100 g) (hL : Q.EquivariantRadialContraction) (hn : n ≤ g)
    (exists_ad_nilpotent_eigenvector_of_row_pairings : Q.DifferentialGenericPoint (θ ∘ x))
    (h_loc_20622 : ∀ p, ∃ P : MvPolynomial (Option (Fin n)) ℤ, Bounded_1 g P ∧
      aeval (fun o : Option (Fin n) => o.elim (θ (x p)) (θ ∘ X.τ)) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (θ (x p)) (θ ∘ X.τ)) (pderiv none P) ≠ 0)
    (hg : G g ≤ s₁) (hlift : ∀ y, Alg_102 s₁ (θ ∘ X.τ) y → ∃ a, Alg_102 s₁ X.τ a ∧ θ a = y)
    {S : Fin Q.r} {b : Fin Q.N ⊕ Fin Q.A → M} (hb : Q.pair_decomposition_compatible_1 (θ ∘ x) S b) :
    ∃ c : Fin Q.N ⊕ Fin Q.A → X.K, (∀ l, Alg_102 s₁ X.τ (c l)) ∧ θ ∘ c = b := by
  have hsize := hS g n Q M (θ ∘ X.τ) (θ ∘ x) hQ hL hn exists_ad_nilpotent_eigenvector_of_row_pairings h_loc_20622 S b hb
  choose c hc hθ using fun l => hlift (b l) (alg_111 hg (hsize l))
  exact ⟨c, hc, funext hθ⟩

private lemma pair_decomposition_compatible_of_map {K M : Type} [Field K] [Field M] {Q : System} (ρ : K →+* M) (x : Fin Q.N → K)
    {S : Fin Q.r} {c : Fin Q.N ⊕ Fin Q.A → K} {b : Fin Q.N ⊕ Fin Q.A → M} (hc : ρ ∘ c = b)
    (h : Q.pair_decomposition_compatible_1 (ρ ∘ x) S b) : Q.pair_decomposition_compatible_1 x S c := by
  intro i
  apply ρ.injective
  rw [map_aeval_int, map_zero, Sum.comp_elim, hc]
  exact h i

private lemma sum_assignment_terms {K M : Type} {N A r : ℕ} (θ : K → M) (w : Fin r × (Fin N → M)) {b : Fin A → M}
    {c : Fin N ⊕ Fin A → K} (hc : θ ∘ c = Sum.elim w.2 b) : w = (w.1, θ ∘ (c ∘ Sum.inl)) :=
  Prod.ext rfl (funext fun p => (congrFun hc (Sum.inl p)).symm)

private lemma local_implicit_function_estimate {K M : Type} [Field K] [Field M] [IsAlgClosed M] (ρ : K →+* M) {t : Fin n → K} {u : K}
    {g k : ℕ} (hk : 0 < k) (hu : Alg_102 g t u) : ∃ y : M, y ^ k = ρ u ∧ Alg_102 (g + g * k) (ρ ∘ t) y := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (ρ u) hk
  obtain ⟨H, hH, hb, hz⟩ := hu
  let f : Option (Fin n) → MvPolynomial (Option (Fin n)) ℤ := fun o => o.elim (X none ^ k) fun l => X (some l)
  have hf : ∀ {R : Type} [CommRing R] (v : R) (t' : Fin n → R),
      aeval (fun o : Option (Fin n) => o.elim v t') (aeval f H) =
        aeval (fun o : Option (Fin n) => o.elim (v ^ k) t') H := by
    intro R _ v t'
    rw [comp_aeval_apply]
    exact congrArg (fun φ : Option (Fin n) → R => aeval φ H) (funext fun o => by cases o <;> simp [f])
  refine ⟨y, hy, aeval f H, fun h => hH ?_, degree_height_aeval_le hb f ?_, ?_⟩
  · apply MvPolynomial.funext
    intro v
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((v none : ℤ) : ℂ) hk
    have h' := hf c fun l => ((v (some l) : ℤ) : ℂ)
    rw [h, map_zero, hc] at h'
    have wed_100 : (fun o : Option (Fin n) => o.elim ((v none : ℤ) : ℂ) fun l => ((v (some l) : ℤ) : ℂ)) =
        (Int.castRingHom ℂ) ∘ v := by
      funext o
      cases o <;> rfl
    rw [wed_100, ← map_aeval_int] at h'
    rw [map_zero, ← coe_aeval_eq_eval]
    have h'' := h'.symm
    rw [eq_intCast] at h''
    exact_mod_cast h''
  · rintro (_ | l)
    · simpa [f] using bounded_pow_1 (degree_coeff_bound_variable (none : Option (Fin n))) k
    · exact effective_form_bound_mono hk (degree_coeff_bound_variable _)
  · rw [hf, hy, option_elim_comp, ← map_aeval_int, hz, map_zero]

private lemma encard_pairs_le {K : Type} {N r : ℕ} {T : Set K} (hT : T.Finite) {F : Set (Fin r × (Fin N → K))}
    (hF : ∀ w ∈ F, ∀ p, w.2 p ∈ T) : F.encard ≤ ((r * T.ncard ^ N : ℕ) : ℕ∞) := by
  classical
  let B : Finset (Fin r × (Fin N → K)) := Finset.univ ×ˢ Fintype.piFinset fun _ => hT.toFinset
  have hsub : F ⊆ (B : Set (Fin r × (Fin N → K))) := by
    intro w hw
    simp only [B, Finset.coe_product, Finset.coe_univ, Set.mem_prod, Set.mem_univ, true_and, Finset.mem_coe,
      Fintype.mem_piFinset, Set.Finite.mem_toFinset]
    exact hF w hw
  calc F.encard ≤ (B : Set (Fin r × (Fin N → K))).encard := Set.encard_le_encard hsub
    _ = ((r * T.ncard ^ N : ℕ) : ℕ∞) := by
      rw [Set.encard_coe_eq_coe_finsetCard, Set.ncard_eq_toFinset_card T hT]
      simp [B, Finset.card_product, Fintype.card_piFinset]
end

theorem multivariate_polynomial_reduction_2 : polynomial_growth_condition_28 := by
  intro G G' hG h_loc_18029 hC hV hS s
  have hg := hG.1
  have exists_strip_exp_power : ∀ {i j : ℕ}, i ≤ j → G^[i] s ≤ G^[j] s := fun h => maj_100 hg h le_rfl
  have hs : ∀ i, s ≤ G^[i] s := fun i => exists_strip_exp_power (Nat.zero_le i)
  have hsG : s + 2 ≤ G s := add_two_le_window hg s
  have hlift : ∀ {i y : ℕ}, y ≤ G^[i] s → i ≤ 99 → y ≤ G' s := fun h hi => (h.trans (exists_strip_exp_power hi)).trans (hG.2 s)
  refine ⟨G^[4] s, ?_, hlift le_rfl (by norm_num), ?_⟩
  · have h_le_3817 : G^[1] s ≤ G^[4] s := exists_strip_exp_power (by norm_num)
    change s + 2 ≤ G^[1] s at hsG
    omega
  intro n Q X E _ _ z x hQ hL hn hx hgen h_arg_9739 h_loc_12021 exists_ad_nilpotent_eigenvector_of_row_pairings
  have h_loc_18392 : ∀ {e : ℕ}, e ≤ G^[5] s → X.DifferentialCoordinateSystem z e := fun h => differential_coordinate_criterion (hlift h (by norm_num)) hgen
  have hN : Q.N ≤ s := hx.1
  have hxs : ∀ p, Alg_102 s X.τ (x p) := hx.2
  have hQs : 2 * Q.N + Q.A + Q.r + Q.q + Q.W + Q.E ≤ s := hQ.1
  have h_le_1022 : 2 * G s ≤ G^[2] s := by
    have := (iterate_bounds_add_mul_pow_2 hg (i := 1) (b := s) (x := G s) (y := G s) le_rfl le_rfl).1
    simpa [two_mul] using this
  have h_le_5658 : G (G s) ≤ G^[4] s := exists_strip_exp_power (i := 2) (by norm_num)
  have hVs := place_aeval hV hn (h_loc_18392 (exists_strip_exp_power (i := 1) (by norm_num))) hxs
  have h_loc_11033 : Q.DifferentialGenericPoint x := by
    obtain ⟨h0, l, hl⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings
    refine ⟨fun i => (hVs (Q.eqn i)).2 (hQ.2 i).1 (h0 i), l, fun h => hl ?_⟩
    rw [← (hVs _).1, h, weighted_absolute_value_extension_val_zero]
  have h_loc_20622 : ∀ p, ∃ P : MvPolynomial (Option (Fin n)) ℤ, Bounded_1 (G s) P ∧
      aeval (fun o : Option (Fin n) => o.elim (x p) X.τ) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (x p) X.τ) (pderiv none P) ≠ 0 :=
    fun p => h_loc_18029.2.2.2.2.2.2.1 X.reconstruction_field s (x p) (hxs p)
  have h_exists_45 : ∀ p, ∃ P : MvPolynomial (Option (Fin n)) ℤ, Bounded_1 (G s) P ∧
      aeval (fun o : Option (Fin n) => o.elim (z.val (x p)) (z.val ∘ X.τ)) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (z.val (x p)) (z.val ∘ X.τ)) (pderiv none P) ≠ 0 := by
    intro p
    obtain ⟨P, hb, h0, h1⟩ := h_loc_20622 p
    exact ⟨P, hb, algebraic_size_evaluation_bound hV (by omega) (by omega)
      (h_loc_18392 ((apply_le_iterate_succ_2 hg h_le_1022).trans (exists_strip_exp_power (by norm_num)))) (alg_111 (by omega) (hxs p)) hb h0 h1⟩
  have h_loc_4582 : Q.Pol_100 (G s) := polynomial_size_bounds_mono_2 (by omega) hQ
  have h_ne_zero_496 : n ≤ G s := by omega
  have complex_function_pairing : ∀ S c, Q.pair_decomposition_compatible_1 x S c → ∀ l, Alg_102 (G^[2] s) X.τ (c l) :=
    fun S c h => hS (G s) n Q X.K X.τ x h_loc_4582 hL h_ne_zero_496 h_loc_11033 h_loc_20622 S c h
  refine ⟨h_loc_11033, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro L' _ ρ w ⟨b, hb⟩
    have : CharZero L' := charZero_of_injective_ringHom ρ.injective
    obtain ⟨c, -, hc⟩ := generic_point_transfer hS ρ x h_loc_4582 hL h_ne_zero_496 (polynomial_relation_map ρ h_loc_11033)
      (fun p => let ⟨P, hP, h0, h1⟩ := h_loc_20622 p; ⟨P, hP, eval_option_specialization_1 ρ h0 h1⟩) h_le_5658
      (fun y hy => h_arg_9739 L' ρ y hy) hb
    refine ⟨(w.1, c ∘ Sum.inl), ⟨c ∘ Sum.inr, ?_⟩, sum_assignment_terms ρ w hc⟩
    exact pair_decomposition_compatible_of_map ρ x (by rw [Sum.elim_comp_inl_inr]; exact hc) hb
  ·
    intro L' _ ρ w ⟨b, hb⟩
    have : CharZero L' := charZero_of_injective_ringHom ρ.injective
    obtain ⟨c, -, hc⟩ := generic_point_transfer hS (ρ ∘ z.val) x h_loc_4582 hL h_ne_zero_496 (polynomial_relation_map ρ exists_ad_nilpotent_eigenvector_of_row_pairings)
      (fun p => let ⟨P, hP, h0, h1⟩ := h_exists_45 p; ⟨P, hP, eval_option_specialization_1 ρ h0 h1⟩) h_le_5658
      (fun y hy => h_loc_12021 L' ρ y hy) hb
    refine ⟨(w.1, z.val ∘ (c ∘ Sum.inl)), ⟨z.val ∘ (c ∘ Sum.inr), ?_⟩, sum_assignment_terms (ρ ∘ z.val) w hc⟩
    refine pair_decomposition_compatible_of_map ρ (z.val ∘ x) ?_ hb
    rw [← Sum.comp_elim, Sum.elim_comp_inl_inr]
    exact hc
  ·
    have hn2 : Fintype.card X.reconstruction_field.τ ≤ G^[2] s := by
      show Fintype.card (Fin n) ≤ G^[2] s
      rw [Fintype.card_fin]; exact hn.trans (hs 2)
    obtain ⟨hfin, hcard⟩ := hC X.reconstruction_field (G^[2] s) hn2
    refine (encard_pairs_le hfin fun w hw p => ?_).trans ?_
    · obtain ⟨b, hb⟩ := hw
      exact complex_function_pairing w.1 _ hb (Sum.inl p)
    have h3 : G (G^[2] s) ≤ G^[3] s := apply_le_iterate_succ_2 hg le_rfl
    have ten_101 : {f | Alg_102 (G^[2] s) X.τ f}.ncard ^ Q.N ≤ G^[4] s :=
      (Nat.pow_le_pow_left (hcard.trans h3) _).trans (iterate_bounds_add_mul_pow_2 hg le_rfl (hN.trans (hs 3))).2.2
    have hmul : Q.r * {f | Alg_102 (G^[2] s) X.τ f}.ncard ^ Q.N ≤ G' s :=
      hlift (iterate_bounds_add_mul_pow_2 hg (i := 4) ((by omega : Q.r ≤ s).trans (hs 4)) ten_101).2.1 (by norm_num)
    exact_mod_cast hmul
  ·
    ext ⟨S, w⟩
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨c, hcs, hc⟩ := generic_point_transfer hS z.val x h_loc_4582 hL h_ne_zero_496 exists_ad_nilpotent_eigenvector_of_row_pairings h_exists_45 h_le_5658
        (fun y hy => h_loc_12021 E (RingHom.id E) y hy) hb
      refine ⟨(S, c ∘ Sum.inl), ⟨c ∘ Sum.inr, fun i => ?_⟩, (sum_assignment_terms z.val (S, w) hc).symm⟩
      have hw : ∀ l, Alg_102 (G^[4] s) X.τ (Sum.elim x c l) := by
        rintro (p | l)
        · exact alg_111 (hs 4) (hxs p)
        · exact hcs l
      have hV4 := place_aeval hV (hn.trans (hs 4)) (h_loc_18392 (apply_le_iterate_succ_2 hg le_rfl)) hw (Q.exists_local_modular_solution S i)
      rw [Sum.elim_comp_inl_inr]
      refine hV4.2 (effective_form_bound_mono (hs 4) ((hQ.2 i).2 S).1) ?_
      rw [Sum.comp_elim, hc]
      exact hb i
    · rintro ⟨⟨S', w'⟩, ⟨b, hb⟩, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
      refine ⟨z.val ∘ b, fun i => ?_⟩
      have hw : ∀ l, Alg_102 (G^[2] s) X.τ (Sum.elim x (Sum.elim w' b) l) := by
        rintro (p | l)
        · exact alg_111 (hs 2) (hxs p)
        · exact complex_function_pairing S' _ hb l
      have hV2 := place_aeval hV (hn.trans (hs 2)) (h_loc_18392 ((apply_le_iterate_succ_2 hg (i := 2) le_rfl).trans (exists_strip_exp_power (by norm_num)))) hw
        (Q.exists_local_modular_solution S' i)
      simp only [Sum.comp_elim] at hV2
      rw [← hV2.1, hb i, weighted_absolute_value_extension_val_zero]
  ·
    rintro w ⟨b, hb⟩
    have hw : ∀ p, Alg_102 (G^[2] s) X.τ (w.2 p) := fun p => complex_function_pairing w.1 _ hb (Sum.inl p)
    refine ⟨⟨hN.trans (hs 4), fun p => alg_111 (exists_strip_exp_power (by norm_num)) (hw p)⟩, ?_⟩
    intro p hp
    have hpos : 0 < Q.wt p := hL.weights.2.2 p hp
    have hdvd : Q.wt p ∣ (Q.W : ℤ) := hL.weights.2.1 p hpos.ne'
    have hle : Q.wt p ≤ Q.W := Int.le_of_dvd (by have := hL.weights.1; omega) hdvd
    obtain ⟨k, hk⟩ : ∃ k : ℕ, Q.wt p = k := ⟨(Q.wt p).toNat, (Int.toNat_of_nonneg hpos.le).symm⟩
    have matrix_comparison_of_local_data : 0 < k := by omega
    have galois_compatibility_of_surjective_hom : k ≤ G^[2] s := (by omega : k ≤ s).trans (hs 2)
    let ρ := algebraMap X.K (AlgebraicClosure X.K)
    obtain ⟨y, hy, uniform_points_of_torsion_orbit_sum⟩ := local_implicit_function_estimate ρ matrix_comparison_of_local_data (hw p)
    have uniform_intermediate_valuation_condition_1 : G^[2] s * k ≤ G^[3] s := (iterate_bounds_add_mul_pow_2 hg (i := 2) le_rfl galois_compatibility_of_surjective_hom).2.1
    have hbound : G^[2] s + G^[2] s * k ≤ G^[4] s := (iterate_bounds_add_mul_pow_2 hg (i := 3) (exists_strip_exp_power (by norm_num)) uniform_intermediate_valuation_condition_1).1
    obtain ⟨a, ha, h_subset_79⟩ := h_arg_9739 (AlgebraicClosure X.K) ρ y (alg_111 hbound uniform_points_of_torsion_orbit_sum)
    refine ⟨a, ha, ?_⟩
    rw [hk, zpow_natCast]
    apply ρ.injective
    rw [map_pow]
    exact (congrArg (· ^ k) h_subset_79).trans hy

end w_arith.PolynomialLinearAlgebra_1.Cone
