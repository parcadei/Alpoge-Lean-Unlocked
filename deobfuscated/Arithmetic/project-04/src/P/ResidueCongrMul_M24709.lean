import P.ResidueBasisLifts_M39371
import P.Place_M37035

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open MvPolynomial NumberField Module Real w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition

private lemma bounded_of_lift {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma alg_of_size_mono {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, bounded_of_lift h hb, he⟩

private lemma lifted_field_basis_mono {n : ℕ} {X : Mie_100 n} {g g' : ℕ} {u : Fin n → X.K} (h : g ≤ g') (hu : X.IntegralDifferentialBasis g u) :
    X.IntegralDifferentialBasis g' u :=
  ⟨fun l => alg_of_size_mono h (hu.1 l), hu.2⟩

private lemma differential_coordinate_system_congr {n : ℕ} {X : Mie_100 n} {E : Type} [Field E] {z : AbsoluteValueExtensionPoint X.K E} {e e' : ℕ} (h : e ≤ e')
    (hz : X.DifferentialCoordinateSystem z e') : X.DifferentialCoordinateSystem z e :=
  fun f hf => hz f (alg_of_size_mono h hf)

private lemma prime_power_window_bounds_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private lemma maj_100 {G : ℕ → ℕ} (hG : Num_100 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (prime_power_window_bounds_1 hG) h b

private lemma finite_place_nat_cast_le_one_4 {E : Type} [Field E] [NumberField E] (v : FinitePlace E) (k : ℕ) :
    v (k : E) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    exact (v.add_le _ _).trans (max_le ih (by simp))

private lemma valuation_factorial_eq_one_of_le {E : Type} [Field E] [NumberField E] (v : FinitePlace E) {k N : ℕ}
    (h : k ≤ N) (hN : v (N.factorial : E) = 1) : v (k.factorial : E) = 1 := by
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial h
  rw [hq, Nat.cast_mul, map_mul] at hN
  have h1 := finite_place_nat_cast_le_one_4 v k.factorial
  have h2 := finite_place_nat_cast_le_one_4 v q
  have h0 : 0 ≤ v (k.factorial : E) := apply_nonneg v _
  have h_loc_23187 : 0 ≤ v (q : E) := apply_nonneg v _
  exact le_antisymm h1 (by nlinarith)

private lemma AbsoluteValueExtensionPoint.residue_congr_mul {K F : Type} [Field K] [Field F] (z : AbsoluteValueExtensionPoint K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  unfold AbsoluteValueExtensionPoint.val
  simp only [hx, hy, z.A.mul_mem hx hy, ↓reduceDIte]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma alg_of_size_derivation_height {G : ℕ → ℕ} (hG : Num_100 G) (hS : Pol_100.EquivariantRadialContraction G) {n : ℕ} (X : Mie_100 n) {g : ℕ}
    (hn : n ≤ g) {u : Fin n → X.K} (hu : ∀ l, Alg_102 g X.τ (u l)) :
    Alg_102 (G^[4] g) X.τ (derivation_height X.D u) := by
  obtain ⟨h_mem_1466, hR, -, -, -, -, -, hD, -⟩ := hS
  let B : FinitelyIndexedField := { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }
  have hg := prime_power_window_bounds_1 hG
  have h_loc_576 : ∀ a i, Alg_102 (G (G (G g))) X.τ (X.D a (u i) / u i) := by
    intro a i
    have extended_function_family : B.Inv_100 (G g) (fun l => X.D a (B.y l)) := by
      refine ⟨?_, ?_, fun l => ?_⟩
      · show Fintype.card (Fin n) ≤ G g
        simpa using hn.trans (hg g)
      · show Fintype.card (Fin n) ≤ G g
        simpa using hn.trans (hg g)
      · show Alg_102 (G g) X.τ (X.D a (X.τ l))
        rw [X.dual a l]
        split_ifs
        · exact_mod_cast (h_mem_1466 B g (u i) (u i) (hu i) (hu i)).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
        · exact_mod_cast (h_mem_1466 B g (u i) (u i) (hu i) (hu i)).2.2.2.2.2 0 (by simp)
    have h1 : Alg_102 (G (G g)) X.τ (X.D a (u i)) :=
      hD B (G g) (X.D a) (u i) extended_function_family (alg_of_size_mono (hg g) (hu i))
    have h2 : Alg_102 (G g) X.τ (u i)⁻¹ := (h_mem_1466 B g (u i) (u i) (hu i) (hu i)).2.2.2.1
    rw [div_eq_mul_inv]
    exact (h_mem_1466 B (G (G g)) _ _ h1 (alg_of_size_mono (hg (G g)) h2)).2.1
  have hcard : Fintype.card (Fin n) ≤ G (G (G g)) := by
    simpa using hn.trans ((hg g).trans ((hg (G g)).trans (hg (G (G g)))))
  exact (hR B (G (G (G g))) (Fin n)).2 (Matrix.of fun a i => X.D a (u i) / u i) hcard h_loc_576

theorem number_field_extension_condition_holds_1 : vojta_conjecture_2 := by
  intro hPL G G' hL hS hV hI hA h_mem_130 s n m X b F E _ _ _ _ z v hO hm hz wed_100 hb
  have hG := hL.1
  have exists_strip_exp_power : ∀ k ≤ 99, G^[k] s ≤ G' s := fun k hk => (maj_100 hG hk s).trans (hL.2 s)
  have hgen : ∀ k ≤ 99, X.DifferentialCoordinateSystem z (G^[k] s) := fun k hk => differential_coordinate_system_congr (exists_strip_exp_power k hk) hz
  have hfac : ∀ k ≤ 99, v ((G^[k] s).factorial : E) = 1 :=
    fun k hk => valuation_factorial_eq_one_of_le v (exists_strip_exp_power k hk) wed_100
  obtain ⟨u₁, c₁, hu₁, h_loc_19963, h_mem_2233, hineq⟩ := h_mem_130 s n m X b F E z v hO.1 hm (hgen 1 (by norm_num))
    (hfac 1 (by norm_num)) hb
  rcases h_mem_2233 with ⟨rfl, hunit⟩ | h_loc_21325
  swap
  · exact ⟨u₁, c₁, lifted_field_basis_mono (exists_strip_exp_power 1 (by norm_num)) hu₁, Or.inr h_loc_21325, hineq⟩
  by_cases szp_100 : ∀ x, Alg_102 (G s) X.τ x → v (z.val x) ≤ 1
  · exact ⟨u₁, 0, lifted_field_basis_mono (exists_strip_exp_power 1 (by norm_num)) hu₁,
      Or.inl ⟨rfl, hA s n X F E z v hO (hgen 1 (by norm_num)) szp_100⟩, hineq⟩
  push Not at szp_100
  obtain ⟨x, hx, hx1⟩ := szp_100
  have hs : s ≤ G s := prime_power_window_bounds_1 hG s
  have h_loc_24668 : polynomial_direction_condition_1 (G s) X.τ := by
    obtain ⟨hn, -, r, w, ⟨hr, hw⟩, h_arg_4632, -⟩ := hO
    exact ⟨X.basis.1, hn.trans hs, r, hr.trans hs, w, fun l => alg_of_size_mono hs (hw l), h_arg_4632⟩
  obtain ⟨u', c, hu', hlo_155, h_loc_14696, hvol, hvc⟩ :=
    hI (G s) n X E z v u₁ x h_loc_24668 (hgen 2 (by norm_num)) (hfac 2 (by norm_num)) hu₁ hunit hx hx1
  have hn₂ : n ≤ G^[2] s := hO.1.trans (maj_100 hG (by norm_num : 0 ≤ 2) s)
  have h_loc_17994 : Alg_102 (G^[6] s) X.τ (derivation_height X.D u') := by
    have := alg_of_size_derivation_height hG hS X hn₂ hu'.1
    rwa [← Function.iterate_add_apply] at this
  have h_le_8229 : n ≤ G^[6] s := hn₂.trans (maj_100 hG (by norm_num) s)
  have h_loc_3688 : Alg_102 (G^[6] s) X.τ c := alg_of_size_mono (maj_100 hG (by norm_num : 2 ≤ 6) s) h_loc_14696
  obtain ⟨-, eva_108, h_mem_1736⟩ := hV (G^[6] s) n X E z h_le_8229 (hgen 7 (by norm_num))
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hu₁.2 (by rw [hvol, zero_mul])
  have bounded_integral_weighted_coeff : z.val c ≠ 0 := (eva_108 c hc0 h_loc_3688).1
  have hzw : z.val (derivation_height X.D u') ≠ 0 := (eva_108 _ hu'.2 h_loc_17994).1
  have hmul : z.val (derivation_height X.D u₁) = z.val c * z.val (derivation_height X.D u') := by
    rw [hvol]
    exact z.residue_congr_mul (hgen 6 (by norm_num) c h_loc_3688) (hgen 6 (by norm_num) _ h_loc_17994)
  have nonvanishing_on_closed_ball_of_frequently : z.val c ∈ Subfield.closure (Set.range (z.val ∘ u₁)) :=
    (h_mem_1736 (Fin n) u₁ fun l => alg_of_size_mono (maj_100 hG (by norm_num : 1 ≤ 6) s) (hu₁.1 l)).2
      (by simpa using h_le_8229) c hlo_155 h_loc_3688
  have hcF : z.val c ∈ IntermediateField.adjoin F (Set.range (z.val ∘ u₁)) :=
    (Subfield.closure_le (t := (IntermediateField.adjoin F (Set.range (z.val ∘ u₁))).toSubfield)).2
      (IntermediateField.subset_adjoin F _) nonvanishing_on_closed_ball_of_frequently
  obtain ⟨a, ha⟩ := h_loc_19963 _ hcF
  have h_le_3467 : 0 ≤ Place_1.log_residue_norm (.inr v : Place_1 E) := ((hPL E).2.1 (.inr v) 1 1).2.2.1
  have h_loc_11709 : Place_1.local_height_1 (.inr v : Place_1 E) (z.val ∘ u') ≤ Place_1.log_residue_norm (.inr v : Place_1 E) := by
    unfold Place_1.local_height_1
    split_ifs
    · exact le_rfl
    · exact h_le_3467
  have hch₁ : Place_1.local_height_1 (.inr v : Place_1 E) (z.val ∘ u₁) = 0 := by
    unfold Place_1.local_height_1
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      exact absurd (hunit i) hi
    · rfl
  refine ⟨u', log (v (z.val c)) + Place_1.local_height_1 (.inr v : Place_1 E) (z.val ∘ u'),
    lifted_field_basis_mono (exists_strip_exp_power 2 (by norm_num)) hu', Or.inr ⟨a, ?_, ha ▸ hvc, ?_⟩, ?_⟩
  · rintro rfl
    rw [map_zero, map_zero] at ha
    exact bounded_integral_weighted_coeff ((map_eq_zero v).1 ha)
  · rw [← ha]
    linarith
  · have aev_102 : X.place_vector_norm z (.inr v) u₁ =
        X.place_vector_norm z (.inr v) u' + (log (v (z.val c)) + Place_1.local_height_1 (.inr v : Place_1 E) (z.val ∘ u')) := by
      simp only [Mie_100.place_vector_norm, hch₁, Place_1.norm]
      rw [hmul, map_mul, Real.log_mul ((map_ne_zero v).2 bounded_integral_weighted_coeff) ((map_ne_zero v).2 hzw)]
      ring
    rw [← aev_102]
    simpa using hineq

end w_arith.PolynomialLinearAlgebra_1.Cone
