module
public import P.AdmissibleMultiIndex_M34581

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V.EffectiveForm_1.Field w_arith.V.AffineRatioCover
open Fintype (card)

namespace multivariate_height_bound_1

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : Bounded_1 g p) :
    Bounded_1 g' p :=
  ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem exceptional_mono_1 {σ R : Type} [CommRing R] {e e' : ℕ} {t : σ → R} (h : e ≤ e')
    (ht : Exceptional_1 e t) : Exceptional_1 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, effective_form_bound_mono h hb, hz⟩

theorem alg_111 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x :=
  exceptional_mono_1 h hx

theorem quot_of_size_mono {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : Quo_100 g w x) : Quo_100 g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := hx
  exact ⟨a, b, effective_form_bound_mono h ha, effective_form_bound_mono h hb, h0, he⟩

theorem pair_bound_mono {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : g ≤ g')
    (hP : height_index_condition g P T) : height_index_condition g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => alg_111 h (hP.2.2.1 b), fun j => effective_form_bound_mono h (hP.2.2.2 j)⟩

section Bounds
variable {G : ℕ → ℕ}

theorem add_two_le_majorant_1 (hG : Num_100 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)

theorem maj_100 (hG : Num_100 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun x => (Nat.le_add_right x 2).trans (add_two_le_majorant_1 hG x)) c _

theorem iterate_mono_of_prime_power_window (hG : Num_100 G) (i : ℕ) {b b' : ℕ} (h : b ≤ b') : G^[i] b ≤ G^[i] b' :=
  hG.1.iterate i h

theorem apply_le_iterate_succ (hG : Num_100 G) {x i b : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

theorem add_mul_le_iterate (hG : Num_100 G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set c := G^[i] b
  have hc : c * c + 2 * c ≤ G c := by
    have h2 : (c + 2) ^ 2 ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.2 c
    nlinarith
  exact ⟨by nlinarith, by nlinarith [Nat.mul_le_mul hx hy]⟩

end Bounds

section Points
variable {K F : Type} [Field K] [Field F]

theorem val_eq_hom_of_mem (z : FieldValuedPoint K F) {a : K} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ :=
  by
  simp [FieldValuedPoint.val, h]

theorem residue_congr_mul (z : FieldValuedPoint K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [val_eq_hom_of_mem z ha, val_eq_hom_of_mem z hb, val_eq_hom_of_mem z (z.A.mul_mem ha hb), ← map_mul]
  rfl

theorem specialize_mv_polynomial {ι : Type} (z : FieldValuedPoint K F) (w : ι → K) (hw : ∀ l, w l ∈ z.A) (p : MvPolynomial ι ℤ) :
    aeval w p ∈ z.A ∧ z.val (aeval w p) = aeval (fun l => z.val (w l)) p := by
  set w' : ι → z.A := fun l => ⟨w l, hw l⟩
  have h1 : aeval w p = (aeval w' p : z.A) :=
    (MvPolynomial.comp_aeval_apply w' z.A.subtype.toIntAlgHom p).symm
  have h2 : z.φ (aeval w' p) = aeval (fun l => z.val (w l)) p := by
    rw [show z.φ (aeval w' p) = z.φ.toIntAlgHom (aeval w' p) from rfl, MvPolynomial.comp_aeval_apply w' z.φ.toIntAlgHom p]
    congr 2
    funext l
    exact (val_eq_hom_of_mem z (hw l)).symm
  refine ⟨h1 ▸ (aeval w' p).2, ?_⟩
  rw [h1, val_eq_hom_of_mem z (aeval w' p).2]
  exact h2

end Points

theorem log_height_le_of_proportional {F ι : Type} [Field F] [AdmissibleAbsValues F] [Finite ι] {v w : ι → F}
    (hw : w ≠ 0) (hvw : ∀ i j, v i * w j = v j * w i) : logHeight v ≤ logHeight w := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
  have hi : w i₀ ≠ 0 := hi₀
  have wed_100 : v = (v i₀ / w i₀) • w := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← hvw i i₀, mul_div_assoc, div_self hi, mul_one]
  by_cases hc : v i₀ / w i₀ = 0
  · rw [wed_100, hc, zero_smul, logHeight_zero]
    exact logHeight_nonneg w
  · rw [wed_100, logHeight_smul_eq_logHeight w hc]

theorem log_abs_number_field_discr_nonneg_1 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem height_le_of_sum_bounds {m k g g₁ R : ℕ} {hp hf H S FS d L E C : ℝ} (hd : 1 ≤ d) (hH : 0 ≤ H) (hL : 0 ≤ L) (hR : 0 < R)
    (hE : 0 ≤ E) (hpf : hp ≤ hf) (hsum : hf ≤ k * H + FS + m * S + (m + 2) * d * Real.log R)
    (h_mem_2241 : FS ≤ m * ((1 / (g₁ + 1) : ℝ) * H + E * (1 + L))) (hm : m * (g + 1) ≤ g₁ + 1)
    (hC : m * E + (m + 2) * R ≤ C) :
    hp / d ≤ m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + C * (1 + L) := by
  have has_matrix_derivative_at_ratio : 0 < d := by linarith
  have hm' : (m : ℝ) * (g + 1) ≤ g₁ + 1 := by exact_mod_cast hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hg₁ : (0 : ℝ) < g₁ + 1 := by positivity
  have h1 : (m : ℝ) * ((1 / (g₁ + 1) : ℝ) * H) ≤ (1 / (g + 1) : ℝ) * H := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hH
    rw [mul_one_div, div_le_div_iff₀ hg₁ hg, one_mul]
    exact hm'
  have exh_100 : Real.log R ≤ R := (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans (by linarith)
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have h2 : (m : ℝ) * (E * (1 + L)) + (m + 2) * d * Real.log R ≤ C * (1 + L) * d := by
    have hA : (m : ℝ) * (E * (1 + L)) ≤ m * E * (1 + L) * d := by
      have : 0 ≤ (m : ℝ) * E * (1 + L) := by positivity
      nlinarith
    have hB : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * R * (1 + L) * d := by
      have hlo_118 : (0 : ℝ) ≤ R := by positivity
      have : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * d * R :=
        mul_le_mul_of_nonneg_left exh_100 (by positivity)
      nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ m + 2) hlo_118) (mul_nonneg hL has_matrix_derivative_at_ratio.le)]
    have hC' : ((m : ℝ) * E + (m + 2) * R) * (1 + L) * d ≤ C * (1 + L) * d := by
      apply mul_le_mul_of_nonneg_right _ has_matrix_derivative_at_ratio.le
      exact mul_le_mul_of_nonneg_right hC (by linarith)
    nlinarith
  rw [div_le_iff₀ has_matrix_derivative_at_ratio]
  have e1 : (m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + C * (1 + L)) * d =
      m * S + k * H + (1 / (g + 1) : ℝ) * H + C * (1 + L) * d := by
    field_simp
    ring
  rw [e1]
  nlinarith

section Bounds
variable {G G' : ℕ → ℕ}

theorem descent_growth_bounds (hL : Lift G G') (g : ℕ) :
    G (G g) ≤ G' g ∧ G (G (G g + G (G g))) ≤ G' g ∧
      (∀ m R exi_145, m ≤ g → R ≤ G g → m * G (G g + exi_145) + (m + 2) * R ≤ G' (g + exi_145)) ∧
      ∀ m, m ≤ g → m * (g + 1) ≤ G g + 1 := by
  have hG := hL.1
  have top : ∀ i b, i ≤ 99 → G^[i] b ≤ G' b := fun i b hi => (maj_100 hG hi b).trans (hL.2 b)
  refine ⟨top 2 g (by norm_num), ?_, ?_, ?_⟩
  · have h1 : G g ≤ G^[2] g := maj_100 hG (i := 1) (j := 2) (by norm_num) g
    have h2 : G g + G (G g) ≤ G^[3] g := (add_mul_le_iterate hG h1 le_rfl).1
    exact (apply_le_iterate_succ hG (apply_le_iterate_succ hG h2)).trans (top 5 g (by norm_num))
  · intro m R exi_145 hm hR
    set b := g + exi_145
    have hg : g ≤ G^[0] b := Nat.le_add_right g exi_145
    have hdn : exi_145 ≤ G^[1] b := (Nat.le_add_left exi_145 g).trans (maj_100 hG (Nat.zero_le 1) b)
    have h_le_422 : G g ≤ G^[1] b := apply_le_iterate_succ hG hg
    have h2 : G g + exi_145 ≤ G^[2] b := (add_mul_le_iterate hG h_le_422 hdn).1
    have h3 : G (G g + exi_145) ≤ G^[3] b := apply_le_iterate_succ hG h2
    have thr_100 : m ≤ G^[3] b := (hm.trans hg).trans (maj_100 hG (Nat.zero_le 3) b)
    have h4 : m * G (G g + exi_145) ≤ G^[4] b := (add_mul_le_iterate hG thr_100 h3).2
    have par_101 : m + 2 ≤ G^[1] b := (Nat.add_le_add_right (hm.trans hg) 2).trans (add_two_le_majorant_1 hG b)
    have h5 : (m + 2) * R ≤ G^[4] b :=
      (add_mul_le_iterate hG par_101 (hR.trans h_le_422)).2.trans (maj_100 hG (by norm_num) b)
    exact (add_mul_le_iterate hG h4 h5).1.trans (top 5 b (by norm_num))
  · intro m hm
    have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.2 g
    nlinarith

end Bounds

theorem number_field_evaluation_bound_1 {G' : ℕ → ℕ} (h_loc_10044 : arithmetic_mv_polynomial_condition_1) {g : ℕ} {P : Pair} {m k N : ℕ}
    {f : Fin N → P.K} {p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ} {q : P.K} (hf : f = 0)
    (hpq : ∀ i, q * f i = aeval P.x (p i)) (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F)
    (hy : Specialises_1 P.x y) :
    logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.projective_height_1 y + (k + 1 / (g + 1) : ℝ) *
      (logHeight y / finrank ℚ F) + G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  have house_zero_2 : (fun i => aeval y (p i)) = 0 := by
    funext i
    exact hy _ (by rw [← hpq i, hf, Pi.zero_apply, mul_zero])
  rw [house_zero_2, logHeight_zero, zero_div]
  have := (h_loc_10044 P F y).2.1
  have := logHeight_nonneg y
  have := log_abs_number_field_discr_nonneg_1 F
  positivity

end multivariate_height_bound_1

open multivariate_height_bound_1 in
theorem equivariant_estimate_lift : lift_equivariant_estimates := by
  classical
  intro h_loc_2605 h_loc_10044 G G' hL h_loc_2020 h_arg_10365 h_loc_16887 h_loc_9818 g P T m k N f 𝒞 p q h_loc_6143 h_loc_24806 hCB _ hpq F _ _ y hy
  have hG := hL.1
  obtain ⟨hb1, hb2, h_mem_2364, h_loc_15306⟩ := descent_growth_bounds hL g
  by_cases hf : f = 0
  · exact Or.inr (number_field_evaluation_bound_1 h_loc_10044 hf hpq F y hy)
  obtain ⟨n, R, u, h_loc_2025, hnR, h_arg_9559, h_arg_11548, hR, hu, blo_104, h_arg_4981⟩ := h_loc_16887 g P T m k N f 𝒞 hf h_loc_24806 h_loc_6143 hCB
  have hg₁ : g ≤ G g := (Nat.le_add_right g 2).trans (add_two_le_majorant_1 hG g)
  obtain ⟨h_arg_1104, h_arg_13243, h_arg_11159⟩ := h_loc_9818 (G g) P T (Fin n) u (pair_bound_mono hg₁ h_loc_24806) h_loc_6143
    (by rw [Fintype.card_fin]; omega) (fun β i => quot_of_size_mono hg₁ (hu β i)) blo_104
  let E : FinitelyIndexedField := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := h_loc_24806.2.1 }
  have h_le_5658 : G g ≤ G (G g) := (Nat.le_add_right _ 2).trans (add_two_le_majorant_1 hG _)
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T (h_loc_24806.2.1.injective.of_comp)
  have hM : P.M + 1 ≤ G g := by have := h_loc_24806.1; have := add_two_le_majorant_1 hG g; omega
  have map_product_le_add_degree_1 : E.Inv_100 (G g + G (G g)) P.x :=
    ⟨by simp only [E, Fintype.card_fin]; omega, by rw [Fintype.card_fin]; omega,
      fun l => alg_111 (by omega) (h_loc_24806.2.2.1 l)⟩
  have h_loc_15553 : subgroup_growth_condition (G g + G (G g)) E.y (h_loc_2025 ∪ h_arg_1104) := by
    refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add h_arg_9559.1 h_arg_13243.1), fun a ha => ?_⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · exact alg_111 (by omega) (h_arg_9559.2 a ha)
    · exact alg_111 (by omega) (h_arg_13243.2 a ha)
  obtain ⟨h, h_loc_16671, log_height_linear_family, h_arg_12494⟩ := h_arg_10365 E _ (Fin (P.M + 1)) P.x (h_loc_2025 ∪ h_arg_1104) map_product_le_add_degree_1 P.integral_comparison_eq h_loc_15553
  by_cases hyh : aeval y h = 0
  · obtain ⟨H, h_ne_zero_173, h_le_2196, h_loc_9833⟩ := h_loc_2020.2.2.2.2.2.2.2.2.1 E (G (G g + G (G g))) (Fin (P.M + 1)) P.x T h rfl
      (fun l => alg_111 ((hg₁.trans h_le_5658).trans ((Nat.le_add_left _ _).trans
        ((Nat.le_add_right _ 2).trans (add_two_le_majorant_1 hG _)))) (h_loc_24806.2.2.1 l)) h_loc_16671 log_height_linear_family
    exact Or.inl ⟨H, h_ne_zero_173, effective_form_bound_mono hb2 h_le_2196, h_loc_9833 F y hy hyh⟩
  obtain ⟨z, h_loc_22566, hzx⟩ := h_arg_12494 F y hy hyh
  have com_102 : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  rcases h_arg_11159 F z (fun a ha => h_loc_22566 a (Finset.mem_union_right _ ha)) with hE | h_mem_2241
  · refine Or.inl (exceptional_mono_1 hb1 ?_)
    convert hE using 1
    funext i
    exact ((hzx (T i)).2).symm
  right
  obtain ⟨hfz, h_loc_7022, h_loc_19454, h_ne_zero_105, local_derivative, h_arg_5162, h_loc_12512⟩ := h_arg_4981 F z (fun a ha => h_loc_22566 a (Finset.mem_union_left _ ha))
  rw [com_102] at h_loc_12512 h_ne_zero_105
  have hy0 : y ≠ 0 := by
    intro h0
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simp [h0] at this
  have hS := h_loc_2605 F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R _ y _ _ _ local_derivative h_arg_5162 hR hfz hy0 h_loc_7022 h_loc_19454
    ((h_loc_10044 P F y).2.2 h_ne_zero_105) h_loc_12512
  have hmem : ∀ i, f i ∈ z.A := fun i => h_loc_22566 _ (Finset.mem_union_left _ (h_arg_11548 i))
  have hxA : ∀ b, P.x b ∈ z.A := fun b => (hzx b).1
  have hpf : logHeight (fun i => aeval y (p i)) ≤ logHeight (fun i => z.val (f i)) := by
    refine log_height_le_of_proportional hfz fun i j => ?_
    have hK : aeval P.x (p i) * f j = aeval P.x (p j) * f i := by
      rw [← hpq i, ← hpq j]
      ring
    have hi := specialize_mv_polynomial z P.x hxA (p i)
    have hj := specialize_mv_polynomial z P.x hxA (p j)
    rw [com_102] at hi hj
    rw [← hi.2, ← hj.2, ← residue_congr_mul z hi.1 (hmem j), ← residue_congr_mul z hj.1 (hmem i), hK]
  have h_loc_6799 : ∑ l : Fin m, adelic_height (fun a => z.val (P.der_117 (u a))) (fun a i => z.val (u a i)) (local_derivative l)
      (h_arg_5162 l) ≤ m * ((1 / (G g + 1) : ℝ) * logHeight y +
        (G (G g + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|)) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin m)) _ _ fun l _ => h_mem_2241 (local_derivative l) (h_arg_5162 l)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, com_102] at this
    exact_mod_cast this
  rw [(h_loc_10044 P F y).1]
  exact height_le_of_sum_bounds (by exact_mod_cast Module.finrank_pos) (logHeight_nonneg y) (log_abs_number_field_discr_nonneg_1 F) hR
    (by positivity) hpf hS h_loc_6799 (by exact_mod_cast h_loc_15306 m (by have := hCB.1; omega))
    (by exact_mod_cast h_mem_2364 m R _ (by have := hCB.1; omega) (by omega))
end w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses
