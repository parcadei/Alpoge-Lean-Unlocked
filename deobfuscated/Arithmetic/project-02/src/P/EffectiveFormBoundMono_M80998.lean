import P.ResidueBasisLifts_M39371
import P.Place_M37035

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open MvPolynomial w_arith.V.EffectiveForm_1

section Values
variable {K F : Type} [Field K] [Field F] (z : AbsoluteValueExtensionPoint K F)

private lemma AbsoluteValueExtensionPoint.val_eq_hom_of_mem {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [AbsoluteValueExtensionPoint.val, h]

private lemma AbsoluteValueExtensionPoint.val_100 : z.val 1 = 1 := by
  rw [AbsoluteValueExtensionPoint.val_eq_hom_of_mem z z.A.one_mem]; exact map_one z.φ

private lemma AbsoluteValueExtensionPoint.residue_congr_mul {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [AbsoluteValueExtensionPoint.val_eq_hom_of_mem z (z.A.mul_mem hx hy), AbsoluteValueExtensionPoint.val_eq_hom_of_mem z hx, AbsoluteValueExtensionPoint.val_eq_hom_of_mem z hy, ← map_mul]; rfl

private lemma AbsoluteValueExtensionPoint.specialize_mv_polynomial {ι : Type} (w : ι → K) (hw : ∀ i, w i ∈ z.A) (p : MvPolynomial ι ℤ) :
    aeval w p ∈ z.A ∧ z.val (aeval w p) = aeval (z.val ∘ w) p := by
  let w' : ι → z.A := fun i => ⟨w i, hw i⟩
  have h1 : aeval w p = z.A.subtype.toIntAlgHom (aeval w' p) := by
    rw [comp_aeval_apply]; rfl
  have hmem : aeval w p ∈ z.A := h1 ▸ (aeval w' p).2
  refine ⟨hmem, ?_⟩
  have h2 : (⟨aeval w p, hmem⟩ : z.A) = aeval w' p := Subtype.ext h1
  have h3 : z.val ∘ w = z.φ.toIntAlgHom ∘ w' := funext fun i => AbsoluteValueExtensionPoint.val_eq_hom_of_mem z (hw i)
  rw [AbsoluteValueExtensionPoint.val_eq_hom_of_mem z hmem, h2, h3]
  exact comp_aeval_apply (f := w') z.φ.toIntAlgHom p

private lemma aeval_int_mem_subring_closure {ι : Type} (f : ι → F) (p : MvPolynomial ι ℤ) :
    aeval f p ∈ Subfield.closure (Set.range f) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (Subfield.subset_closure ⟨i, rfl⟩)

end Values

section CommonModulusApproximation_1

private lemma effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, effective_form_bound_mono h hb, he⟩

private lemma bounded_of_variable_or_constant {σ : Type} (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simpa [support_one] using Nat.one_le_two_pow

private lemma degree_coeff_bound_variable {σ : Type} [DecidableEq σ] (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).le, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  norm_num

private lemma succ_le_prime_power_window_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b + 1 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans' (by omega) |>.trans (hG.2 b)

private lemma le_iterate_of_prime_power_window_1 {G : ℕ → ℕ} (hG : Num_100 G) : ∀ (k b : ℕ), b ≤ G^[k] b
  | 0, _ => le_rfl
  | k + 1, b => by
    rw [Function.iterate_succ_apply']
    exact (le_iterate_of_prime_power_window_1 hG k b).trans ((Nat.le_succ _).trans (succ_le_prime_power_window_1 hG _))

private lemma iterate_window_mono_1 {G : ℕ → ℕ} (hG : Num_100 G) {k m : ℕ} (h : k ≤ m) (b : ℕ) : G^[k] b ≤ G^[m] b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate k) (le_iterate_of_prime_power_window_1 hG j b)

end CommonModulusApproximation_1

namespace Mie_100
variable {n : ℕ} (X : Mie_100 n)

private def reconstruction_field : FinitelyIndexedField where
  K := X.K
  τ := Fin n
  y := X.τ
  indep := X.basis.1

private lemma aeval_lie_word_ne_zero {H : MvPolynomial (Fin n) ℤ} (hH : H ≠ 0) : aeval X.τ H ≠ 0 := by
  intro h
  apply hH
  have h1 : aeval X.τ (map (algebraMap ℤ ℚ) H) = 0 := by rw [aeval_map_algebraMap]; exact h
  have h2 := X.basis.1.eq_zero_of_aeval_eq_zero _ h1
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

private lemma alg_of_size_coordinate_1 {G : ℕ → ℕ} (h_mem_1466 : Pol_100.integral_subfield_condition_1 G) (l : Fin n) : Alg_102 (G 1) X.τ (X.τ l) := by
  have h0 : Alg_102 1 X.τ (0 : X.K) := ⟨MvPolynomial.X none, X_ne_zero _, degree_coeff_bound_variable _, by simp⟩
  exact (h_mem_1466 X.reconstruction_field 1 0 0 h0 h0).2.2.2.2.1 l

variable {E : Type} [Field E] (z : AbsoluteValueExtensionPoint X.K E) {G : ℕ → ℕ} {e : ℕ}

private lemma specialize_ne_zero_and_inv (hG : Num_100 G) (h_mem_1466 : Pol_100.integral_subfield_condition_1 G) (hgen : X.DifferentialCoordinateSystem z e) {g : ℕ} (hg : G g ≤ e)
    {x : X.K} (hx0 : x ≠ 0) (hx : Alg_102 g X.τ x) : z.val x ≠ 0 ∧ z.val x⁻¹ = (z.val x)⁻¹ := by
  have hinv : Alg_102 (G g) X.τ x⁻¹ := (h_mem_1466 X.reconstruction_field g x x hx hx).2.2.2.1
  have hxA := hgen x (alg_111 (((Nat.le_succ g).trans (succ_le_prime_power_window_1 hG g)).trans hg) hx)
  have h_loc_1265 := hgen _ (alg_111 hg hinv)
  have hmul : z.val x * z.val x⁻¹ = 1 := by
    rw [← AbsoluteValueExtensionPoint.residue_congr_mul z hxA h_loc_1265, mul_inv_cancel₀ hx0, AbsoluteValueExtensionPoint.val_100]
  exact ⟨left_ne_zero_of_mul_eq_one hmul, eq_inv_of_mul_eq_one_right hmul⟩

private lemma alg_size_aeval_bounded (hG : Num_100 G) (h_mem_1466 : Pol_100.integral_subfield_condition_1 G) (hR : Pol_100.is_adapted_family G) (hgen : X.DifferentialCoordinateSystem z e)
    {g : ℕ} (hg : G (G g) ≤ e) {ι : Type} (w : ι → X.K) (hw : ∀ i, Alg_102 g X.τ (w i))
    (p : MvPolynomial ι ℤ) (hp : Bounded_1 g p) (eva_108 : aeval w p ≠ 0) : z.val (aeval w p) ≠ 0 := by
  have hq : Quo_100 g w (aeval w p) := ⟨p, 1, hp, bounded_of_variable_or_constant g, by simp, by simp⟩
  have hx : Alg_102 (G g) X.τ (aeval w p) := (hR X.reconstruction_field g ι).1 w _ hw hq
  exact (X.specialize_ne_zero_and_inv z hG h_mem_1466 hgen hg eva_108 hx).1

end Mie_100

theorem scheme_criterion_2 : admissibility_core_hypothesis_1 := by
  intro G G' hL hS s n X E _ z hns hgen
  obtain ⟨hG, exists_strip_exp_power⟩ := hL
  obtain ⟨h_mem_1466, hR, -, -, hQ, -⟩ := hS
  have hle : ∀ k ≤ 99, G^[k] s ≤ G' s := fun k hk => (iterate_window_mono_1 hG hk s).trans (exists_strip_exp_power s)
  have h1 : G s ≤ G' s := hle 1 (by norm_num)
  have h2 : G (G s) ≤ G' s := hle 2 (by norm_num)
  have h3 : G (G (G s)) ≤ G' s := hle 3 (by norm_num)
  have hs : ∀ x, Alg_102 s X.τ x → x ∈ z.A := fun x hx =>
    hgen x (alg_111 ((Nat.le_succ s).trans ((succ_le_prime_power_window_1 hG s).trans h1)) hx)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨H, h_ne_zero_173, h_loc_24104, h_loc_9833⟩
    have hτ : ∀ l, Alg_102 (G (s + 1)) X.τ (X.τ l) := fun l =>
      alg_111 (hG.1 (by omega)) (X.alg_of_size_coordinate_1 h_mem_1466 l)
    have hg : G (G (G (s + 1))) ≤ G' s :=
      (hG.1 (hG.1 (hG.1 (succ_le_prime_power_window_1 hG s)))).trans (hle 4 (by norm_num))
    have hgs : s ≤ G (s + 1) := (Nat.le_succ s).trans ((Nat.le_succ _).trans (succ_le_prime_power_window_1 hG _))
    have h_mem_890 : ∀ l, X.τ l ∈ z.A := fun l =>
      hgen _ (alg_111 ((show G (s + 1) ≤ G (G (G (s + 1))) from le_iterate_of_prime_power_window_1 hG 2 _).trans hg) (hτ l))
    apply X.alg_size_aeval_bounded z hG h_mem_1466 hR hgen hg X.τ hτ H (effective_form_bound_mono hgs h_loc_24104) (X.aeval_lie_word_ne_zero h_ne_zero_173)
    rw [(AbsoluteValueExtensionPoint.specialize_mv_polynomial z X.τ h_mem_890 H).2]
    exact h_loc_9833
  · exact fun x hx0 hx => X.specialize_ne_zero_and_inv z hG h_mem_1466 hgen h1 hx0 hx
  · intro ι _ w hw
    have h_lt_62 : ∀ i, w i ∈ z.A := fun i => hs _ (hw i)
    refine ⟨fun p => ⟨(AbsoluteValueExtensionPoint.specialize_mv_polynomial z w h_lt_62 p).2, fun hp hz => ?_⟩, fun hcard x hx hxs => ?_⟩
    · by_contra eva_108
      exact X.alg_size_aeval_bounded z hG h_mem_1466 hR hgen h2 w hw p hp eva_108 ((AbsoluteValueExtensionPoint.specialize_mv_polynomial z w h_lt_62 p).2.trans hz)
    · obtain ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, hab⟩ :=
        (hQ X.reconstruction_field s ι w x ⟨(show Fintype.card X.reconstruction_field.τ = n from Fintype.card_eq_nat_card.trans
          ((Nat.card_eq_fintype_card (α := Fin n)).trans (Fintype.card_fin n))).le.trans hns, hcard, hw⟩ hxs hx : Quo_100 (G s) w x)
      have hwG : ∀ i, Alg_102 (G s) X.τ (w i) := fun i =>
        alg_111 ((Nat.le_succ s).trans (succ_le_prime_power_window_1 hG s)) (hw i)
      have hbv := X.alg_size_aeval_bounded z hG h_mem_1466 hR hgen h3 w hwG b hb analytic_polynomial_condition_of_special_linear
      obtain ⟨h_loc_5200, h_loc_18735⟩ := AbsoluteValueExtensionPoint.specialize_mv_polynomial z w h_lt_62 b
      obtain ⟨-, h_arg_4533⟩ := AbsoluteValueExtensionPoint.specialize_mv_polynomial z w h_lt_62 a
      have com_102 : z.val (aeval w b) * z.val x = z.val (aeval w a) := by
        rw [← AbsoluteValueExtensionPoint.residue_congr_mul z h_loc_5200 (hs x hxs)]
        exact congrArg z.val hab
      have hxv : z.val x = aeval (z.val ∘ w) a / aeval (z.val ∘ w) b := by
        rw [← h_arg_4533, ← h_loc_18735, eq_div_iff hbv, mul_comm, com_102]
      rw [hxv]
      exact div_mem (aeval_int_mem_subring_closure _ a) (aeval_int_mem_subring_closure _ b)

end w_arith.PolynomialLinearAlgebra_1.Cone
