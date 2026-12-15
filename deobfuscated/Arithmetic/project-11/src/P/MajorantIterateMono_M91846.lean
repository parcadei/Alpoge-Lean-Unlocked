import P.PolynomialSizeBounds_M22050

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open w_arith w_arith.V Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V.EffectiveForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

section Degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

omit [Fact p.Prime] in
private theorem adjoin_rank_subadditivity (ω : ι → ℝ) (a b : Mat_100 dep) : finrank_adjoin_le_card_of_galois_labels p ω (a + b) = finrank_adjoin_le_card_of_galois_labels p ω a + finrank_adjoin_le_card_of_galois_labels p ω b
    := by
  simp [finrank_adjoin_le_card_of_galois_labels, map_add]

private theorem mem_weight_filtration_mono {ω : ι → ℝ} {x y : ℝ} {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K ω x) (h : x
    ≤ y) :
    Q ∈ weight_filtration_1 p dep K ω y :=
  mem_iff_support_weight_le.2 fun b hb => (mem_iff_support_weight_le.1 hQ b hb).trans h

private theorem mul_mem_real_weight_filtration {ω : ι → ℝ} {x y : ℝ} {P Q : Pol_101 K dep} (hP : P ∈ weight_filtration_1 p dep K ω x)
    (hQ : Q ∈ weight_filtration_1 p dep K ω y) : P * Q ∈ weight_filtration_1 p dep K ω (x + y) := by
  classical
  rw [mem_iff_support_weight_le] at hP hQ ⊢
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul P Q ha)
  rw [adjoin_rank_subadditivity]
  exact add_le_add (hP b hb) (hQ c hc)

private theorem one_mem_weight_filtration_zero_1 (ω : ι → ℝ) : (1 : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω 0 := by
  rw [mem_iff_support_weight_le]
  intro a ha
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp [finrank_adjoin_le_card_of_galois_labels]

private theorem pow_mem_weight_filtration_3 {ω : ι → ℝ} {x : ℝ} {P : Pol_101 K dep} (hP : P ∈ weight_filtration_1 p dep K ω x) (k :
    ℕ) :
    P ^ k ∈ weight_filtration_1 p dep K ω (k * x) := by
  induction k with
  | zero => simpa using one_mem_weight_filtration_zero_1 ω
  | succ k ih =>
    rw [pow_succ]
    have h := mul_mem_real_weight_filtration ih hP
    rwa [show (k : ℝ) * x + x = ((k + 1 : ℕ) : ℝ) * x by push_cast; ring] at h

private theorem variable_eq_coordinate_polynomial (ω : ι → ℝ) (v : RelationTerm dep) : (X v : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω (ω v.1.1 *
    exists_monic_division_degree_bound p v) := by
  rw [mem_iff_support_weight_le]
  intro a ha
  have ha' : a ∈ (monomial (Finsupp.single v 1) (1 : K)).support := ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
  simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum_single_index]

omit [Fact p.Prime] in
private theorem label_weight_nonneg (a : Mat_100 dep) : 0 ≤ finrank_adjoin_le_card_of_galois_labels p (1 : ι → ℝ) a := by
  unfold finrank_adjoin_le_card_of_galois_labels
  rw [Finsupp.weight_apply]
  exact Finset.sum_nonneg fun v _ =>
    nsmul_nonneg (by simp only [Pi.one_apply, one_mul, exists_monic_division_degree_bound]; positivity) _

end Degrees

section Growth
variable {a : ℕ} {G : ℕ → ℕ}

private theorem square_le_majorant (hG : is_monotone_majorant a G) (x : ℕ) : (x + 2) ^ 2 ≤ G x := by
  calc (x + 2) ^ 2 ≤ (a + x + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤
          a + 10) 2))
    _ = power_growth_bound a x := rfl
    _ ≤ G x := hG.2 x

private theorem growth_bounds_sum_and_product (hG : is_monotone_majorant a G) {u v z : ℕ} (hu : u ≤ z) (wed_100 : v ≤ z) : u + v + u *
    v ≤ G z := by
  have := square_le_majorant hG z
  nlinarith [Nat.mul_le_mul hu wed_100]

private theorem maj_100 (hG : is_monotone_majorant a G) {i j x y : ℕ} (hij : i ≤ j) (hxy : x ≤ y) :
    G^[i] x ≤ G^[j] y := by
  have exists_square_parameter_configuration : ∀ k z, G^[k] z ≤ G^[k + 1] z := fun k z => by
    rw [Function.iterate_succ_apply']
    have := square_le_majorant hG (G^[k] z)
    nlinarith
  calc G^[i] x ≤ G^[i] y := (hG.1.iterate i) hxy
    _ ≤ G^[j] y := by
      induction hij with
      | refl => exact le_rfl
      | step _ ih => exact ih.trans (exists_square_parameter_configuration _ _)

private theorem majorant_le_iterate_succ (hG : is_monotone_majorant a G) {i x y : ℕ} (h : x ≤ G^[i] y) : G x ≤ G^[i + 1] y
    := by
  rw [Function.iterate_succ_apply']
  exact hG.1 h

end Growth

section Points
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ}

private theorem witt_condition_base_change {I : Ideal (MvPolynomial γ ℤ)} {c : γ → WittVector p (padic_matrix_set_transform p)} (hc :
    vanishes_on_ideal I c)
    (S : Type) [CommRing S] [Algebra (padic_matrix_set_transform p) S] :
    vanishes_on_ideal I fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c g) := by
  intro f hf
  have h := congrArg (WittVector.map (algebraMap (padic_matrix_set_transform p) S)) (hc f hf)
  rw [map_zero] at h
  rw [← h, MvPolynomial.aeval_def, MvPolynomial.aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

end Points

section h_arg_4007
variable {a : ℕ} {G : ℕ → ℕ}

private theorem fourth_power_le_majorant (hG : is_monotone_majorant a G) (x : ℕ) : (a + x + 2) ^ 4 ≤ G x := by
  calc (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤
          a + 10) 2))
    _ = power_growth_bound a x := rfl
    _ ≤ G x := hG.2 x

private theorem le_iterate_of_le_of_le (hG : is_monotone_majorant a G) {u i j x : ℕ} (h : u ≤ G^[i] x) (hij : i ≤ j) : u
    ≤ G^[j] x :=
  h.trans (maj_100 hG hij le_rfl)

private theorem add_le_iterate_succ_of_le_iterate_2 (hG : is_monotone_majorant a G) {u v i x : ℕ} (hu : u ≤ G^[i] x) (wed_100 : v ≤ G^[i] x) :
    u + v ≤ G^[i + 1] x := by
  have := growth_bounds_sum_and_product hG hu wed_100
  rw [Function.iterate_succ_apply']
  omega

private theorem iterate_mul_iterate_le_succ (hG : is_monotone_majorant a G) {u v i x : ℕ} (hu : u ≤ G^[i] x) (wed_100 : v ≤ G^[i] x) :
    u * v ≤ G^[i + 1] x := by
  have := growth_bounds_sum_and_product hG hu wed_100
  rw [Function.iterate_succ_apply']
  omega

private theorem le_majorant_iterate (hG : is_monotone_majorant a G) (i x : ℕ) : x ≤ G^[i] x :=
  maj_100 hG (Nat.zero_le i) le_rfl

end h_arg_4007

section zilber_pink_height_condition_1
variable {γ Φ : Type} {s : ℕ}

private theorem polynomial_bound_monotone {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g') (hP :
    Bounded_1 g P) :
    Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem height_polynomial_bound_mono_2 {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {g g' : ℕ} (h :
    g ≤ g')
    (hq : height_polynomial_bound g q) : height_polynomial_bound g' q :=
  ⟨hq.1.trans h, fun k => polynomial_bound_monotone h (hq.2 k)⟩

private theorem normalized_gap_basis_mono [Fintype γ] [Fintype Φ] {𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ Unit} {I : Ideal
    (MvPolynomial
    γ ℤ)} {g g' : ℕ}
    (hV : theta_value_entry_nonvanishing g 𝓜 I) (h : g ≤ g') : theta_value_entry_nonvanishing g' 𝓜 I :=
  ⟨hV.1, hV.2.1, hV.2.2.1.trans h, polynomial_bound_monotone h hV.2.2.2.1, height_polynomial_bound_mono_2 h hV.2.2.2.2.1,
    fun f => height_polynomial_bound_mono_2 h (hV.2.2.2.2.2.1 f), fun β => polynomial_bound_monotone h (hV.2.2.2.2.2.2
        β)⟩

private theorem total_degree_eval_linear_le_2 {σ τ R : Type} [CommRing R] (F : MvPolynomial σ ℤ)
    (x : σ → MvPolynomial τ R) (hx : ∀ i, (x i).totalDegree ≤ 1) :
    (eval₂ (Int.castRingHom _) x F).totalDegree ≤ F.totalDegree := by
  rw [eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  have h0 : ((Int.castRingHom (MvPolynomial τ R)) (F.coeff d)).totalDegree = 0 := by
    rw [eq_intCast, ← map_intCast (C : R →+* MvPolynomial τ R), totalDegree_C]
  calc _ ≤ 0 + ∑ i ∈ d.support, (x i ^ d i).totalDegree :=
        (totalDegree_mul _ _).trans (add_le_add h0.le (totalDegree_finsetProd _ _))
    _ ≤ ∑ i ∈ d.support, d i := by
        rw [zero_add]
        exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (by nlinarith [hx i])
    _ ≤ F.totalDegree := le_totalDegree hd

end zilber_pink_height_condition_1

section Sections
variable {p : ℕ} [Fact p.Prime] {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ} {𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s
    Φ Unit}
  {I : Ideal (MvPolynomial γ ℤ)} {𝒞 : LaurentExponentData Φ η ψ ζ} {n : ℕ} {c : γ → WittVector p (padic_matrix_set_transform p)}

private def single_variable_term {ι : Type} (hn : 0 < n) (l : ι) : RelationTerm fun _ : ι => n := ⟨(l, 0), hn⟩

private theorem variable_mem_weight_filtration {ι : Type} (hn : 0 < n) (l : ι) :
    (X (single_variable_term hn l) : IntegralPolynomialModel.polynomial_coordinate_index (padic_matrix_set_transform p) n ι) ∈ weight_filtration_1 p
        (fun _ : ι => n) (padic_matrix_set_transform p) 1 (1 / (p : ℝ) ^ (n - 1))
        := by
  have h := variable_eq_coordinate_polynomial (p := p) (K := padic_matrix_set_transform p) (1 : ι → ℝ) (single_variable_term (n := n) hn l)
  convert h using 1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [Pi.one_apply, one_mul, exists_monic_division_degree_bound, single_variable_term, zero_add, pow_one, Nat.add_sub_cancel]
  congr 1
  rw [one_div, ← inv_pow, eq_div_iff (pow_ne_zero _ hp), inv_pow, pow_succ, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hp), one_mul]

private theorem pow_coeff_zero {S : Type} [CommRing S] (x : WittVector p S) (k : ℕ) :
    (x ^ k).coeff 0 = x.coeff 0 ^ k := map_pow WittVector.constantCoeff x k

private theorem weighted_frame_mono {b D k k' : ℕ} {P : IntegralPolynomialModel.polynomial_coordinate_index (padic_matrix_set_transform p) n Φ} (hP :
    Wei_100 𝓜 𝒞 p n c b D
    k P)
    (hk : k ≤ k') : Wei_100 𝓜 𝒞 p n c b D k' P := fun f =>
  let ⟨R, hR, wed_100⟩ := hP f
  ⟨R, mem_weight_filtration_mono hR (by exact_mod_cast hk), wed_100⟩

private theorem clear_power_denominators {S : Type} [CommRing S] (A E Y W x₁ x₂ : S) (D r q i N : ℕ) (hN : r *
    q = i + N)
    (hYW : Y * W = 1) : (A * Y ^ D) ^ q * E * (x₁ - x₂) ^ i =
      (A * Y ^ (D + r)) ^ q * (E * ((x₁ * W - x₂ * W) ^ i * W ^ N)) := by
  have key : Y ^ (r * q) * W ^ i * W ^ N = 1 := by
    rw [mul_assoc, ← pow_add, ← hN, ← mul_pow, hYW, one_pow]
  have e1 : (A * Y ^ (D + r)) ^ q = (A * Y ^ D) ^ q * Y ^ (r * q) := by
    rw [pow_add, ← mul_assoc, mul_pow (A * Y ^ D), ← pow_mul]
  have e2 : (x₁ * W - x₂ * W) ^ i = (x₁ - x₂) ^ i * W ^ i := by rw [← sub_mul, mul_pow]
  rw [e1, e2]
  linear_combination (-((A * Y ^ D) ^ q * E * (x₁ - x₂) ^ i)) * key

private theorem weighted_frame_mul_variable_pow (hn : 0 < n) (hH : presentation_ideal_condition_1 𝓜 I) (hc :
    vanishes_on_ideal I c) {b D
    k : ℕ}
    {P : IntegralPolynomialModel.polynomial_coordinate_index (padic_matrix_set_transform p) n Φ} (hP : Wei_100 𝓜 𝒞 p n c b D k P) (a₁ a₂ : Φ) {i r : ℕ}
        (hir : i ≤ r) :
    Wei_100 𝓜 𝒞 p n c b (D + r) (k + r) (P * (X (single_variable_term hn a₁) - X (single_variable_term hn a₂)) ^ i)
        := by
  intro f
  obtain ⟨R, hR, h_loc_16840⟩ := hP f
  have tangent_size_one_of_height_axioms : 1 ≤ p ^ (n - 1) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have h_le_91 : i ≤ r * p ^ (n - 1) := hir.trans (Nat.le_mul_of_pos_right r tangent_size_one_of_height_axioms)
  let Z : Option Φ → IntegralPolynomialModel.polynomial_coordinate_index (padic_matrix_set_transform p) n (ζ ⊕ Option Φ) :=
      fun o => X (single_variable_term hn (Sum.inr o))
  refine ⟨R * ((Z (some a₁) - Z (some a₂)) ^ i * Z none ^ (r * p ^ (n - 1) - i)), ?_, ?_⟩
  · have hw := fun o => variable_mem_weight_filtration (p := p) hn (Sum.inr o : ζ ⊕ Option Φ)
    have h := mul_mem_real_weight_filtration hR (mul_mem_real_weight_filtration (pow_mem_weight_filtration_3 (Submodule.sub_mem _ (hw (some
        a₁)) (hw (some a₂))) i)
      (pow_mem_weight_filtration_3 (hw none) (r * p ^ (n - 1) - i)))
    refine mem_weight_filtration_mono h (le_of_eq ?_)
    have hp : (p : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out :
        p.Prime).ne_zero)
    rw [Nat.cast_sub h_le_91]
    push_cast
    field_simp
    ring
  · intro S _ _ T Θ v u exists_ad_nilpotent_eigenvector_of_row_pairings
    have hinv := (hH _ _ T Θ v (witt_condition_base_change hc S) exists_ad_nilpotent_eigenvector_of_row_pairings.1 exists_ad_nilpotent_eigenvector_of_row_pairings.2.1 exists_ad_nilpotent_eigenvector_of_row_pairings.2.2).2.1 f.2
    have hYW : (v f.2).coeff 0 * (v (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hinv, WittVector.one_coeff_zero]
    obtain ⟨N, hN⟩ : ∃ N, r * p ^ (n - 1) = i + N := ⟨_, (Nat.add_sub_cancel' h_le_91).symm⟩
    rw [map_mul, map_pow, map_sub, h_loc_16840 S T Θ v u exists_ad_nilpotent_eigenvector_of_row_pairings, hN, Nat.add_sub_cancel_left]
    simp only [padic_coordinate_eval, LaurentExponentData.eval_unit_relation, LaurentExponentData.unit_coordinate_assignment, WittVector.mul_coeff_zero,
        pow_coeff_zero, Z,
      map_mul, map_pow, map_sub, ev_variable]
    simp only [single_variable_term, Sum.elim_inr, Option.elim_some, Option.elim_none,
        WittVector.mul_coeff_zero, one_mul]
    exact clear_power_denominators _ _ _ _ _ _ _ _ _ _ _ hN hYW

end Sections

section Discriminant
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} {n : ℕ}

private def specialized_witt_polynomial (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ Unit) (c : γ → WittVector p (padic_matrix_set_transform p)) (q : ℕ) :
    MvPolynomial (Fin
    s) (padic_matrix_set_transform p) :=
  eval₂ (Int.castRingHom _) (Sum.elim (fun g => C ((c g).coeff 0 ^ q)) X) 𝓜.dl

private theorem specialization_total_degree_le (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ Unit) (c : γ → WittVector p (padic_matrix_set_transform
    p)) (q : ℕ) :
    (specialized_witt_polynomial 𝓜 c q).totalDegree ≤ 𝓜.dl.totalDegree :=
  total_degree_eval_linear_le_2 _ _ fun i => by
    cases i with
    | inl g => simp only [Sum.elim_inl, totalDegree_C, zero_le_one]
    | inr l => simp only [Sum.elim_inr, totalDegree_X, le_refl]

private theorem aeval_frame_transform (hn : 0 < n) {S : Type} [CommRing S] [Algebra (padic_matrix_set_transform p) S] (T : WittCoordinateLift p (Fin s)
    S)
    (h : MvPolynomial (Fin s) (padic_matrix_set_transform p)) :
    ev (padic_matrix_set_transform p) (fun _ : Fin s => n) T (disjoint_average_norm_dist_bounds p (fun _ : Fin s => n) (padic_matrix_set_transform p) h) =
      aeval (fun l => (T l).coeff 0 ^ p ^ (n - 1)) h := by
  have : (ev (padic_matrix_set_transform p) (fun _ : Fin s => n) T).comp (disjoint_average_norm_dist_bounds p (fun _ : Fin s => n) (padic_matrix_set_transform p)) =
      aeval fun l => (T l).coeff 0 ^ p ^ (n - 1) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, disjoint_average_norm_dist_bounds, aeval_X, aeval_X, map_pow]
    congr 1
    have hu : (exists_universal_support_polynomial p (fun _ : Fin s => n) (padic_matrix_set_transform p) l).coeff 0 = X (single_variable_term hn l) := by
      simp [exists_universal_support_polynomial, hn, single_variable_term]
    rw [hu, ev_variable]
    rfl
  exact DFunLike.congr_fun this h

private theorem padic_coordinate_transform_identity (hn : 0 < n) (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ Unit) (c : γ → WittVector
    p (padic_matrix_set_transform p)) {S
    : Type}
    [CommRing S] [Algebra (padic_matrix_set_transform p) S] [CharP S p] (T : WittCoordinateLift p (Fin s) S) :
    ev (padic_matrix_set_transform p) (fun _ : Fin s => n) T (disjoint_average_norm_dist_bounds p (fun _ : Fin s => n) (padic_matrix_set_transform p) (specialized_witt_polynomial 𝓜 c (p ^ (n - 1))))
        =
      (eval_sum_vars
          (fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c g)) T 𝓜.dl).coeff 0 ^ p ^ (n - 1)
          := by
  have : ExpChar S p := ExpChar.prime (Fact.out : p.Prime)
  rw [aeval_frame_transform hn, specialized_witt_polynomial]
  have key : (aeval (fun l => (T l).coeff 0 ^ p ^ (n - 1)) : MvPolynomial (Fin s) (padic_matrix_set_transform p) →ₐ[padic_matrix_set_transform p]
      S).toRingHom.comp
      (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C ((c g).coeff 0 ^ p ^ (n - 1))) X)) =
      (iterateFrobenius S p (n - 1)).comp (WittVector.constantCoeff.comp
        (eval_sum_vars (fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c g)) T)) := by
    refine ringHom_ext (fun r => by simp) fun l => ?_
    cases l with
    | inl g => simp [eval_sum_vars, iterateFrobenius_def, WittVector.map_coeff]
    | inr l => simp [eval_sum_vars, iterateFrobenius_def]
  have := DFunLike.congr_fun key 𝓜.dl
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, iterateFrobenius_def] at this
  exact this

end Discriminant

section analytic_image_condition_3
variable {p : ℕ} [Fact p.Prime] {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ} {𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s
    Φ Unit}
  {𝒞 : LaurentExponentData Φ η ψ ζ} {n : ℕ} {c : γ → WittVector p (padic_matrix_set_transform p)}

omit [Fact p.Prime] in
private theorem label_rank_bound {J : Mat_100 fun _ : Fin s => n}
    {q : (Mat_100 fun _ : Fin s => n) × (Mat_100 fun _ : Fin s => n)} (hq : q ∈
        Finset.HasAntidiagonal.antidiagonal J) : finrank_adjoin_le_card_of_galois_labels p 1 q.1 ≤ finrank_adjoin_le_card_of_galois_labels p 1 J ∧ finrank_adjoin_le_card_of_galois_labels p 1 q.2 ≤ finrank_adjoin_le_card_of_galois_labels p 1 J
        := by
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  rw [← hq, adjoin_rank_subadditivity]
  exact ⟨le_add_of_nonneg_right (label_weight_nonneg _), le_add_of_nonneg_left (label_weight_nonneg _)⟩

private theorem weighted_substitution_bound_1 {Y : Type} [Fintype Y] {b D e : ℕ} (A : Y →
    IntegralPolynomialModel.polynomial_coordinate_index (padic_matrix_set_transform p) n (Fin
    s))
    (P : Y → IntegralPolynomialModel.polynomial_coordinate_index (padic_matrix_set_transform p) n Φ) (h : MvPolynomial (Fin s) (padic_matrix_set_transform p)) (h0 : h ≠ 0) (exists_weighted_homogeneous_monic_relation
        : h.totalDegree ≤
        e)
    (hA : ∀ y, A y ∈ weight_filtration_1 p _ _ 1 e) (hP : ∀ y, Wei_100 𝓜 𝒞 p n c b D e (P y))
    (com_102 : ∀ (S : Type) [CommRing S] [Algebra (padic_matrix_set_transform p) S] T Θ (v : WittCoordinateLift p Φ S), WittCoordinatePoint 𝓜 p c T Θ v
        →
      ev (padic_matrix_set_transform p) _ T (disjoint_average_norm_dist_bounds p (fun _ : Fin s => n) _ h) = ∑ y, ev (padic_matrix_set_transform p) _ T (A y) * ev (padic_matrix_set_transform p) _ v (P
          y)) :
    degree_parameter_condition 𝓜 𝒞 p n c b D e := by
  let split_variable_equiv := Fintype.equivFin Y
  refine ⟨Fintype.card Y, fun i => A (split_variable_equiv.symm i), fun i => P (split_variable_equiv.symm i), h, h0, exists_weighted_homogeneous_monic_relation,
    fun i => ⟨hA _, hP _⟩, ?_⟩
  intro S _ _ T Θ v exists_ad_nilpotent_eigenvector_of_row_pairings
  rw [com_102 S T Θ v exists_ad_nilpotent_eigenvector_of_row_pairings]
  exact (Equiv.sum_comp split_variable_equiv.symm fun y => ev (padic_matrix_set_transform p) _ T (A y) * ev (padic_matrix_set_transform p) _ v (P y)).symm

end analytic_image_condition_3

theorem arithmetic_polynomial_vanishing_holds : arithmetic_polynomial_vanishing := by
  intro h_ne_79 a G G' h_loc_22189 hJC h_le_3282 hST h_loc_5202 γ Φ η ψ ζ _ _ _ _ s 𝓜 I 𝒞 n g hV hn hns
  have hG := h_loc_22189.1
  obtain ⟨hH, ⟨a₁, a₂, f₁, f₂, hΘ⟩, hB⟩ := id hV
  obtain ⟨D', hD', h_le_532⟩ := hST γ Φ s 𝓜 I n (2 * (s + 1) * n) g hV hn
  have hgt : g + n + 2 * (s + 1) * n ≤ G g := by
    have h4 := fourth_power_le_majorant hG g
    have h1 : n ≤ a + g + 2 := by omega
    have h2 : s + 1 ≤ a + g + 2 := by omega
    have h3 : g ≤ a + g + 2 := by omega
    have h5 : 2 ≤ a + g + 2 := by omega
    have abv_100 : 2 * (s + 1) * n ≤ 2 * ((a + g + 2) * (a + g + 2)) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul h2 h1)
    have h7 : 2 * (a + g + 2) ≤ (a + g + 2) * (a + g + 2) := Nat.mul_le_mul_right _ h5
    have h_loc_9582 : 4 * ((a + g + 2) * (a + g + 2)) ≤ (a + g + 2) ^ 4 := by
      rw [show (a + g + 2) ^ 4 = ((a + g + 2) * (a + g + 2)) * ((a + g + 2) * (a + g + 2)) by ring]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h5 h5)
    omega
  have h_le_8671 : D' ≤ G^[2] g := hD'.trans (hG.1 hgt)
  have hg2 : 2 * g + g ≤ G^[2] g := by
    have := square_le_majorant hG g
    have := le_iterate_of_le_of_le hG (i := 1) (j := 2) (x := g) (u := G g) le_rfl (by norm_num)
    nlinarith
  refine ⟨2 * g + D' + g, ?_, ?_⟩
  · have h := add_le_iterate_succ_of_le_iterate_2 hG hg2 h_le_8671
    have h_loc_102 := le_iterate_of_le_of_le hG h (by norm_num : 2 + 1 ≤ 9)
    have := h_loc_22189.2 g
    omega
  intro b p _ hp c hc h_le_6322
  have hx0 : g ≤ G^[0] (g + b) := by simp
  have analytic_polynomial_condition_of_special_linear : b ≤ G^[0] (g + b) := by simp
  have hg₁ : b * g + 2 * g ≤ G^[1] (g + b) := by
    have := growth_bounds_sum_and_product hG (le_refl (g + b)) (le_refl (g + b))
    simp only [Function.iterate_one]
    nlinarith
  have h_le_5576 : G (b * g + 2 * g) ≤ G^[2] (g + b) := majorant_le_iterate_succ hG hg₁
  have h_le_1988 : D' ≤ G^[2] (g + b) := h_le_8671.trans (maj_100 hG le_rfl (by omega))
  have hg₂ : G (b * g + 2 * g) + D' ≤ G^[3] (g + b) := add_le_iterate_succ_of_le_iterate_2 hG h_le_5576 h_le_1988
  have hgx : ∀ i, g ≤ G^[i] (g + b) := fun i => (by omega : g ≤ g + b).trans (le_majorant_iterate hG i
      _)
  have hfin : ∀ u, u ≤ G^[9] (g + b) → u ≤ G' (g + b) := fun u hu => hu.trans (h_loc_22189.2 _)
  obtain ⟨P, hPdeg, h_arg_3374, h_loc_22168⟩ := h_ne_79 γ Φ η ψ ζ s 𝓜 I 𝒞 n g g b hV hn p c hc h_le_6322
  have h_le_5533 : g ≤ b * g + 2 * g := by nlinarith
  obtain ⟨N, h_le_8308, P', h_le_1891, lie_103, h_loc_86⟩ :=
    h_le_3282 γ Φ s 𝓜 I n (b * g + 2 * g) (normalized_gap_basis_mono hV h_le_5533) hn (by omega) p c hc P hPdeg h_arg_3374
  obtain ⟨e₁, he₁, h_arg_9786⟩ := h_loc_5202 s n (G (b * g + 2 * g)) (by omega) hn
  have h_le_8369 : e₁ ≤ G^[3] (g + b) := he₁.trans (majorant_le_iterate_succ hG h_le_5576)
  have hpe : e₁ < p := (hfin _ (le_iterate_of_le_of_le hG h_le_8369 (by norm_num))).trans_lt hp
  obtain ⟨m, J, A, h, log_height_linear_family, h_le_6853, h_loc_16210, hme_112⟩ := h_arg_9786 p hpe (padic_matrix_set_transform p) N lie_103 h_le_8308
  obtain ⟨Δ, hΔ⟩ := h_le_532 p c hc
  have h_le_4981 : g ≤ G (b * g + 2 * g) + D' := by
    have h1 : b * g + 2 * g ≤ G (b * g + 2 * g) := by
      have := square_le_majorant hG (b * g + 2 * g); nlinarith
    omega
  obtain ⟨E, hE, h_arg_7521⟩ := hJC γ Φ s 𝓜 I n (G (b * g + 2 * g) + D') (normalized_gap_basis_mono hV h_le_4981) hn (by
      omega)
  choose! B h_loc_8252 h_loc_15781 using h_arg_7521 p c hc
  have h_loc_4299 : E ≤ G^[4] (g + b) := hE.trans (majorant_le_iterate_succ hG hg₂)
  have h_le_8422 : 𝓜.W.natDegree ≤ g := hB.2.2.1.1
  let MatrixModules : IntegralPolynomialModel.polynomial_coordinate_index (padic_matrix_set_transform p) n Φ := X (single_variable_term hn a₁) - X (single_variable_term hn a₂)
  by_cases hδ : specialized_witt_polynomial 𝓜 c (p ^ (n - 1)) = 0
  ·
    refine ⟨0, Fin.elim0, Fin.elim0, 1, one_ne_zero, by simp, fun i => i.elim0, ?_⟩
    intro S _ _ T Θ v exists_ad_nilpotent_eigenvector_of_row_pairings
    rcases subsingleton_or_nontrivial S with hS | hS
    · exact Subsingleton.elim _ _
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (padic_matrix_set_transform p) S).injective p
    exfalso
    have hu : IsUnit ((eval_sum_vars
        (fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c g)) T 𝓜.dl).coeff
        0 ^
        p ^ (n - 1)) := (exists_ad_nilpotent_eigenvector_of_row_pairings.1.map WittVector.constantCoeff).pow _
    rw [← padic_coordinate_transform_identity hn 𝓜 c T, hδ, map_zero, map_zero] at hu
    exact not_isUnit_zero hu
  refine weighted_substitution_bound_1 (Y := Σ i : Fin m, {q // q ∈ Finset.HasAntidiagonal.antidiagonal (J
      i)} ×
      Fin 𝓜.W.natDegree) (fun y => A y.1 * B (Δ y.2.1.1.2 P') y.2.2) (fun y => Δ y.2.1.1.1 P * MatrixModules
          ^ (y.2.2 : ℕ))
    (h * specialized_witt_polynomial 𝓜 c (p ^ (n - 1)) ^ E) (mul_ne_zero log_height_linear_family (pow_ne_zero _ hδ)) ?_ ?_ ?_ ?_
  ·
    refine (totalDegree_mul _ _).trans ((add_le_add h_le_6853 ((totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ ((specialization_total_degree_le 𝓜 c _).trans hB.2.1.1)))).trans (hfin _ ?_))
    have h5 := iterate_mul_iterate_le_succ hG h_loc_4299 (hgx 4)
    have abv_100 := add_le_iterate_succ_of_le_iterate_2 hG (le_iterate_of_le_of_le hG h_le_8369 (by norm_num : 3 ≤ 5)) h5
    exact le_iterate_of_le_of_le hG abv_100 (by norm_num)
  ·
    intro y
    have hq := label_rank_bound (p := p) y.2.1.2
    have hmem := (hΔ _ (hq.2.trans (hme_112 y.1).1)).1 _ P' h_le_1891
    refine mem_weight_filtration_mono (mul_mem_real_weight_filtration (hme_112 y.1).2 (h_loc_8252 _ hmem y.2.2)) ?_
    have h4 := majorant_le_iterate_succ hG hg₂
    have h5 := add_le_iterate_succ_of_le_iterate_2 hG (le_iterate_of_le_of_le hG h_le_8369 (by norm_num : 3 ≤ 4)) h4
    exact_mod_cast hfin _ (le_iterate_of_le_of_le hG h5 (by norm_num))
  ·
    intro y
    have hq := label_rank_bound (p := p) y.2.1.2
    have h1 := (hΔ _ (hq.1.trans (hme_112 y.1).1)).2.1 η ψ ζ 𝒞 b (2 * g) (b * g + 2 * g) P h_loc_22168
    have h2 := weighted_frame_mul_variable_pow hn hH hc h1 a₁ a₂ (i := y.2.2) (r := g) (y.2.2.2.le.trans h_le_8422)
    refine weighted_frame_mono h2 (hfin _ ?_)
    have h3 := add_le_iterate_succ_of_le_iterate_2 hG (le_iterate_of_le_of_le hG hg₁ (by norm_num : 1 ≤ 2)) h_le_1988
    have h4 := add_le_iterate_succ_of_le_iterate_2 hG h3 (hgx 3)
    exact le_iterate_of_le_of_le hG h4 (by norm_num)
  ·
    intro S _ _ T Θ v exists_ad_nilpotent_eigenvector_of_row_pairings
    rcases subsingleton_or_nontrivial S with hS | hS
    · exact Subsingleton.elim _ _
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (padic_matrix_set_transform p) S).injective p
    have h_ne_zero_973 : Θ.coeff 0 = ev (padic_matrix_set_transform p) _ v MatrixModules := by
      have hd := (hΘ (WittVector p S) _ T Θ v (witt_condition_base_change hc S) exists_ad_nilpotent_eigenvector_of_row_pairings.1 exists_ad_nilpotent_eigenvector_of_row_pairings.2.1 exists_ad_nilpotent_eigenvector_of_row_pairings.2.2).1
      rw [← hd, map_sub, ev_variable, ev_variable]
      change WittVector.constantCoeff (v a₁ - v a₂) =
        WittVector.constantCoeff (v a₁) - WittVector.constantCoeff (v a₂)
      exact map_sub _ _ _
    rw [map_mul, map_mul, map_pow, map_pow, padic_coordinate_transform_identity hn 𝓜 c T, h_loc_16210, map_sum, Finset.sum_mul,
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, (hΔ (J i) (hme_112 i).1).2.2 N P P' h_loc_86 S T Θ v exists_ad_nilpotent_eigenvector_of_row_pairings, Fintype.sum_prod_type,
      ← Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal (J i)), Finset.mul_sum,
          Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hq := label_rank_bound (p := p) q.2
    have h_loc_12674 := h_loc_15781 _ ((hΔ _ (hq.2.trans (hme_112 i).1)).1 _ P' h_le_1891) S T Θ v exists_ad_nilpotent_eigenvector_of_row_pairings
    calc _ = ev (padic_matrix_set_transform p) _ T (A i) * ev (padic_matrix_set_transform p) _ v (Δ q.1.1 P) *
          ((eval_sum_vars
              (fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c g)) T 𝓜.dl).coeff 0 ^ (E * p
              ^ (n - 1)) *
            ev (padic_matrix_set_transform p) _ v (Δ q.1.2 P')) := by
          rw [← pow_mul, Nat.mul_comm (p ^ (n - 1)) E]
          ring
      _ = _ := by
          rw [h_loc_12674, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, map_mul, map_pow, h_ne_zero_973]
          ring

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
