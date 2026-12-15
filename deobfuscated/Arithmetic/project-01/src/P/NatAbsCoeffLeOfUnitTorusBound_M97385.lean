module
public import P.AffineRatioCover_M61271
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33
open MvPolynomial w_arith.V.EffectiveForm_1 Fintype Matrix
open scoped Nat

section linear_system_solution_quot_size_bound
variable {R C : Type} [Fintype R] [Fintype C]

theorem abs_dot_product_le_2 {ι : Type} [Fintype ι] (u v : ι → ℤ) {X Y : ℤ} (hu : ∀ i, |u i| ≤ X)
    (wed_100 : ∀ i, |v i| ≤ Y) : |u ⬝ᵥ v| ≤ card ι * (X * Y) := by
  calc |u ⬝ᵥ v| ≤ ∑ i, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, X * Y := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_mul (hu i) (wed_100 i) (abs_nonneg _) ((abs_nonneg _).trans (hu i))
    _ = card ι * (X * Y) := by simp [Finset.card_univ]

theorem clear_rational_system_denominators (M : Matrix R C ℤ) (c : R → ℤ) {r n B : ℕ} (hr : card R ≤ r) (hn : card C ≤ n)
    (hM : ∀ i j, (M i j).natAbs ≤ B) (hc : ∀ i, (c i).natAbs ≤ B)
    (hme_100 : ∃ v : C → ℚ, M.map (Int.castRingHom ℚ) *ᵥ v = Int.castRingHom ℚ ∘ c) :
    ∃ (N : ℕ) (w : C → ℤ), 0 < N ∧ N ≤ n ! * (r * B * B + 1) ^ n ∧
      (∀ j, (w j).natAbs ≤ n * (n * (n ! * (r * B * B + 1) ^ n * (r * B * B + 1)))) ∧
      M *ᵥ w = (N : ℤ) • c := by
  classical
  obtain ⟨v, wed_100⟩ := hme_100
  set f := Int.castRingHom ℚ with hf
  let col : C → R → ℚ := fun j i => f (M i j)
  obtain ⟨κ, a, ha, hlo_136, hli⟩ := exists_linearIndependent' ℚ col
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  have hκ : card κ ≤ n := (Fintype.card_le_of_injective a ha).trans hn
  let Q : Matrix C κ ℤ := Matrix.of fun j s => if a s = j then 1 else 0
  let P : Matrix R κ ℤ := M * Q
  have hP : ∀ i s, P i s = M i (a s) := by
    intro i s; simp [P, Q, Matrix.mul_apply]
  let Γ : Matrix κ κ ℤ := Pᵀ * P
  have cast_mul_vec_zmod : ∀ {X Y : Type} [Fintype Y] (A : Matrix X Y ℤ) (u : Y → ℤ),
      f ∘ (A *ᵥ u) = A.map f *ᵥ (f ∘ u) := fun A u => funext fun i => RingHom.map_mulVec f A u i
  have h_loc_10111 : ∀ u : κ → ℚ, P.map f *ᵥ u = ∑ s, u s • col (a s) := by
    intro u; ext i; simp [mulVec, dotProduct, Finset.sum_apply, hP, col, mul_comm]
  have h_loc_15457 : M.map f *ᵥ v = ∑ j, v j • col j := by
    ext i; simp [mulVec, dotProduct, Finset.sum_apply, col, mul_comm]
  obtain ⟨y, hy⟩ : ∃ y : κ → ℚ, P.map f *ᵥ y = f ∘ c := by
    have hmem : f ∘ c ∈ Submodule.span ℚ (Set.range (col ∘ a)) := by
      rw [hlo_136, ← wed_100, h_loc_15457]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hmem
    exact ⟨y, by rw [h_loc_10111]; exact hy⟩
  have hΓ : Γ.map f = (P.map f)ᵀ * P.map f := by simp [Γ, Matrix.map_mul, Matrix.transpose_map]
  have h_loc_618 : (Γ.map f).det = f Γ.det := by rw [RingHom.map_det]; rfl
  have dif_105 : Γ.det ≠ 0 := by
    intro h0
    have h_loc_23187 : (Γ.map f).det = 0 := by rw [h_loc_618, h0, map_zero]
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h_loc_23187
    have h_loc_14659 : P.map f *ᵥ u = 0 := by
      have h1 : (P.map f *ᵥ u) ⬝ᵥ (P.map f *ᵥ u) = 0 := by
        have h2 : u ⬝ᵥ (Γ.map f *ᵥ u) = 0 := by rw [hu, dotProduct_zero]
        rwa [hΓ, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at h2
      exact dotProduct_self_eq_zero.1 h1
    rw [h_loc_10111] at h_loc_14659
    exact hu0 (funext (Fintype.linearIndependent_iff.1 hli u h_loc_14659))
  let ws : κ → ℤ := Γ.adjugate *ᵥ (Pᵀ *ᵥ c)
  have hadj : Γ.adjugate.map f = (Γ.map f).adjugate := RingHom.map_adjugate f Γ
  have h_loc_14679 : f ∘ ws = f Γ.det • y := by
    rw [cast_mul_vec_zmod, cast_mul_vec_zmod, hadj, Matrix.transpose_map, ← hy, mulVec_mulVec y (P.map f)ᵀ, ← hΓ, mulVec_mulVec,
      adjugate_mul, smul_mulVec, one_mulVec, h_loc_618]
  have hws : P *ᵥ ws = Γ.det • c := by
    have h1 : f ∘ (P *ᵥ ws) = f ∘ (Γ.det • c) := by
      rw [cast_mul_vec_zmod, h_loc_14679, mulVec_smul, hy]
      ext i; simp
    funext i
    exact Int.cast_injective (congrFun h1 i)
  set E : ℕ := r * B * B + 1 with hE
  have habs : ∀ {x : ℤ} {b : ℕ}, x.natAbs ≤ b → |x| ≤ (b : ℤ) := fun h => by
    rw [Int.abs_eq_natAbs]; exact_mod_cast h
  have log_height_nat_cast_le_finrank_mul : ∀ {x : ℤ} {b : ℕ}, |x| ≤ (b : ℤ) → x.natAbs ≤ b := fun h => by
    rw [Int.abs_eq_natAbs] at h; exact_mod_cast h
  have h_le_7969 : ∀ i s, |P i s| ≤ (B : ℤ) := fun i s => by rw [hP]; exact habs (hM _ _)
  have h_loc_19953 : (card R : ℤ) * ((B : ℤ) * B) ≤ E := by
    have : (card R : ℤ) ≤ r := by exact_mod_cast hr
    push_cast [hE]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) B) (Nat.cast_nonneg (α := ℤ) B)]
  have h_le_5136 : ∀ s t, |Γ s t| ≤ (E : ℤ) := fun s t => by
    change |(Pᵀ * P) s t| ≤ _
    rw [Matrix.mul_apply']
    exact (abs_dot_product_le_2 _ _ (fun i => h_le_7969 i s) (fun i => h_le_7969 i t)).trans h_loc_19953
  have h_le_6781 : ∀ s, |(Pᵀ *ᵥ c) s| ≤ (E : ℤ) := fun s =>
    (abs_dot_product_le_2 (fun i => P i s) c (fun i => h_le_7969 i s) (fun i => habs (hc i))).trans h_loc_19953
  have number_field_polynomial_4 : (1 : ℤ) ≤ E := by rw [hE]; exact_mod_cast Nat.le_add_left 1 _
  have h_loc_11122 : ∀ X : Matrix κ κ ℤ, (∀ s t, |X s t| ≤ E) → |X.det| ≤ ((n ! * E ^ n : ℕ) : ℤ) := by
    intro X hX
    refine (Matrix.det_le (abv := AbsoluteValue.abs) hX).trans ?_
    rw [nsmul_eq_mul]; push_cast
    exact mul_le_mul (by exact_mod_cast Nat.factorial_le hκ) (pow_le_pow_right₀ number_field_polynomial_4 hκ) (by positivity)
      (by positivity)
  have h_le_759 : ∀ s t, |Γ.adjugate s t| ≤ ((n ! * E ^ n : ℕ) : ℤ) := by
    intro s t
    rw [adjugate_apply]
    refine h_loc_11122 _ fun i j => ?_
    rcases eq_or_ne i t with rfl | hi
    · rw [updateRow_self]
      rcases eq_or_ne j s with rfl | hj
      · simpa using number_field_polynomial_4
      · simp [hj]
    · rw [updateRow_ne hi]; exact h_le_5136 i j
  have h_le_5711 : ∀ s, |ws s| ≤ ((n * (n ! * E ^ n * E) : ℕ) : ℤ) := fun s => by
    refine (abs_dot_product_le_2 (fun t => Γ.adjugate s t) _ (h_le_759 s) h_le_6781).trans ?_
    have : (card κ : ℤ) ≤ n := by exact_mod_cast hκ
    push_cast
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hwb : ∀ j, |(Q *ᵥ ws) j| ≤ ((n * (n * (n ! * E ^ n * E)) : ℕ) : ℤ) := fun j => by
    refine (abs_dot_product_le_2 (fun s => Q j s) ws (X := 1) (fun s => ?_) h_le_5711).trans ?_
    · simp only [Q, of_apply]; split_ifs <;> simp
    · have : (card κ : ℤ) ≤ n := by exact_mod_cast hκ
      push_cast
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right this (by positivity)
  refine ⟨Γ.det.natAbs, Γ.det.sign • (Q *ᵥ ws), Int.natAbs_pos.2 dif_105, log_height_nat_cast_le_finrank_mul (h_loc_11122 Γ h_le_5136), fun j => ?_, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero dif_105, one_mul]
    exact log_height_nat_cast_le_finrank_mul (hwb j)
  · rw [mulVec_smul, mulVec_mulVec, hws, smul_smul, Int.sign_mul_self_eq_natAbs]
end linear_system_solution_quot_size_bound

theorem exponent_le_sum_2 {σ : Type} (d : σ →₀ ℕ) (i : σ) : d i ≤ d.sum fun _ e => e := by
  classical
  by_cases hi : i ∈ d.support
  · exact Finset.single_le_sum (f := fun i => d i) (fun _ _ => Nat.zero_le _) hi
  · simp [Finsupp.notMem_support_iff.1 hi]

section h_arg_10860
variable {σ : Type} [Fintype σ]

open Classical in
def bounded_exponents_1 (σ : Type) [Fintype σ] (k : ℕ) : Finset (σ →₀ ℕ) :=
  (Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ : σ => k)).filter fun d => (d.sum fun _ e => e) ≤ k

theorem mem_bounded_exponents_iff {k : ℕ} {d : σ →₀ ℕ} : d ∈ bounded_exponents_1 σ k ↔ (d.sum fun _ e => e) ≤ k := by
  simp only [bounded_exponents_1, Finset.mem_filter, Finset.mem_Iic, and_iff_right_iff_imp]
  intro h
  rw [Finsupp.le_def]
  intro i
  simpa using (exponent_le_sum_2 d i).trans h

theorem card_bounded_exponents_le (k : ℕ) : (bounded_exponents_1 σ k).card ≤ (k + 1) ^ card σ := by
  classical
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finsupp.card_Iic]
  calc _ ≤ (k + 1) ^ (Finsupp.equivFunOnFinite.symm fun _ : σ => k).support.card :=
        Finset.prod_le_pow_card _ _ _ fun i _ => by simp
    _ ≤ (k + 1) ^ card σ := Nat.pow_le_pow_right (Nat.succ_pos _) (Finset.card_le_univ _)

variable {R : Type} [CommRing R] {μ ι : Type}

def truncated_coefficient_matrix (A : Matrix μ ι (MvPolynomial σ R)) (D E : ℕ) :
    Matrix (μ × bounded_exponents_1 σ E) (ι × bounded_exponents_1 σ D) R :=
  Matrix.of fun p q => if (q.2 : σ →₀ ℕ) ≤ p.2 then (A p.1 q.1).coeff (p.2 - q.2) else 0

def polynomial_of_bounded_coefficients (D : ℕ) (w : ι × bounded_exponents_1 σ D → R) : ι → MvPolynomial σ R :=
  fun i => ∑ d : bounded_exponents_1 σ D, monomial (d : σ →₀ ℕ) (w (i, d))

theorem coeff_eq_zero_or_exists (D : ℕ) (w : ι × bounded_exponents_1 σ D → R) (i : ι) (d : σ →₀ ℕ) :
    (polynomial_of_bounded_coefficients D w i).coeff d = if h : d ∈ bounded_exponents_1 σ D then w (i, ⟨d, h⟩) else 0 := by
  classical
  simp only [polynomial_of_bounded_coefficients, coeff_sum, coeff_monomial]
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨d, h⟩]
    · simp
    · intro d' hd'
      have : (d' : σ →₀ ℕ) ≠ d := fun e => hd' (Subtype.ext e)
      simp [this]
  · refine Finset.sum_eq_zero fun d' _ => ?_
    have : (d' : σ →₀ ℕ) ≠ d := fun e => h (e ▸ d'.2)
    simp [this]

theorem total_degree_of_bounded_coefficients (D : ℕ) (w : ι × bounded_exponents_1 σ D → R) (i : ι) :
    (polynomial_of_bounded_coefficients D w i).totalDegree ≤ D :=
  totalDegree_finsetSum_le fun d _ => (totalDegree_monomial_le _ _).trans (mem_bounded_exponents_iff.1 d.2)

theorem polynomial_of_coefficients_eq (D : ℕ) (x : ι → MvPolynomial σ R) (hx : ∀ i, (x i).totalDegree ≤ D) :
    polynomial_of_bounded_coefficients D (fun q => (x q.1).coeff q.2) = x := by
  funext i
  ext d
  rw [coeff_eq_zero_or_exists]
  split_ifs with h
  · rfl
  · refine (coeff_eq_zero_of_totalDegree_lt ((hx i).trans_lt ?_)).symm
    rw [mem_bounded_exponents_iff, not_le] at h
    exact h

theorem coeff_eq_truncated_matrix_mul_vec [Fintype ι] (A : Matrix μ ι (MvPolynomial σ R)) (D E : ℕ) (w : ι × bounded_exponents_1 σ D → R)
    (m : μ) (e : bounded_exponents_1 σ E) : ((A *ᵥ polynomial_of_bounded_coefficients D w) m).coeff e = (truncated_coefficient_matrix A D E *ᵥ w) (m, e) := by
  simp [mulVec, dotProduct, polynomial_of_bounded_coefficients, Finset.mul_sum, coeff_mul_monomial', truncated_coefficient_matrix,
    Fintype.sum_prod_type]

theorem truncated_coefficient_matrix_map {S : Type} [CommRing S] (f : R →+* S) (A : Matrix μ ι (MvPolynomial σ R)) (D E : ℕ) :
    truncated_coefficient_matrix (A.map (map f)) D E = (truncated_coefficient_matrix A D E).map f := by
  ext p q
  simp only [truncated_coefficient_matrix, of_apply, map_apply, coeff_map]
  split_ifs <;> simp

end h_arg_10860

theorem nat_abs_coeff_le_of_unit_torus_bound {σ : Type} {g : ℕ} {p : MvPolynomial σ ℤ} (h : Bounded_1 g p) (a : σ →₀ ℕ) :
    (p.coeff a).natAbs ≤ 2 ^ g := by
  classical
  by_cases ha : a ∈ p.support
  · exact (Finset.single_le_sum (f := fun a => (p.coeff a).natAbs) (fun _ _ => Nat.zero_le _) ha).trans h.2
  · simp [notMem_support_iff.1 ha]

theorem log_parameter_lower_bound {G G' : ℕ → ℕ} (hL : Lift G G') {g β D P Q E : ℕ} (hβ : β ≤ G g) (hD : D = g + β)
    (hP : P = (D + g + 1) ^ g) (hQ : Q = g * P) (hE : E = Q * 2 ^ g * 2 ^ g + 1) :
    D ≤ G' g ∧ Q ! * E ^ Q ≤ G' g ∧ P * (Q * (Q * (Q ! * E ^ Q * E))) ≤ G' g := by
  subst hD hP hQ hE
  have h := hL.1
  have h0 : g ≤ G^[0] g := le_rfl
  have h1 : β ≤ G^[1] g := by simpa using hβ
  have analytic_norm_bound_eq : g + β ≤ G^[2] g := h.lev_100 (h.up h0 (by norm_num)) h1
  have bounded_field_representation_one : 1 ≤ G^[2] g := le_trans (by norm_num) (h.thousand_le_majorant g)
  have h_loc_2606 : g + β + g ≤ G^[3] g := h.lev_100 analytic_norm_bound_eq (h.up h0 (by norm_num))
  have h_le_2542 : g + β + g + 1 ≤ G^[4] g := h.lev_100 h_loc_2606 (h.up bounded_field_representation_one (by norm_num))
  have h_loc_11658 : (g + β + g + 1) ^ g ≤ G^[5] g := h.pow_le_span_bounded_monomials h_le_2542 (h.up h0 (by norm_num))
  have h_le_5342 : g * (g + β + g + 1) ^ g ≤ G^[6] g := h.mat_101 (h.up h0 (by norm_num)) h_loc_11658
  have hB : 2 ^ g ≤ G^[1] g := h.two_pow_succ_le_of_scale_separation h0
  have h7 := h.mat_101 h_le_5342 (h.up hB (by norm_num))
  have h_loc_9582 := h.mat_101 h7 (h.up hB (by norm_num))
  have h_loc_24087 := h.lev_100 h_loc_9582 (h.up bounded_field_representation_one (by norm_num))
  have hF := h.factorial_mul_exp_pow_le h_le_5342
  have h_le_784 := h.pow_le_span_bounded_monomials h_loc_24087 (h.up h_le_5342 (by norm_num))
  have hN := h.mat_101 (h.up hF (by norm_num)) h_le_784
  have h12 := h.mat_101 hN (h.up h_loc_24087 (by norm_num))
  have h13 := h.mat_101 (h.up h_le_5342 (by norm_num)) h12
  have h_le_3817 := h.mat_101 (h.up h_le_5342 (by norm_num)) h13
  have h_lt_190 := h.mat_101 (h.up h_loc_11658 (by norm_num)) h_le_3817
  exact ⟨hL.le analytic_norm_bound_eq (by norm_num), hL.le hN (by norm_num), hL.le h_lt_190 (by norm_num)⟩

theorem polynomial_relation_of_interpolation : elimination_of_lifted_substitution := by
  intro hH G G' hL h_loc_12608 g σ μ ι _ _ _ A b hA hb hme_100
  classical
  obtain ⟨hcard, h_loc_23078⟩ := hA
  have is_unit_of_matrix_base_change : ∀ p : MvPolynomial σ ℤ, (map_int_coefficients ℚ p).totalDegree ≤ p.totalDegree := fun p =>
    Finset.sup_mono (support_map_subset (Int.castRingHom ℚ) p)
  have hβ : degreeBound_1 (card σ) g ≤ G g := h_loc_12608 _ _ (by omega)
  obtain ⟨x, hx⟩ := hme_100
  obtain ⟨x', h_loc_954, h_arg_6227⟩ := (hH g ℚ σ μ ι (A.map (map_int_coefficients ℚ)) (by omega)
    (fun m i => (is_unit_of_matrix_base_change _).trans (h_loc_23078 m i).1)).2 x g fun m => by
      rw [hx]; exact (is_unit_of_matrix_base_change _).trans (hb m).1
  obtain ⟨D, hD⟩ : ∃ D, D = g + degreeBound_1 (card σ) g := ⟨_, rfl⟩
  rw [← hD] at h_arg_6227
  obtain ⟨P, hP⟩ : ∃ P, P = (D + g + 1) ^ g := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = g * P := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Q * 2 ^ g * 2 ^ g + 1 := ⟨_, rfl⟩
  obtain ⟨h_le_3096, h_le_6503, h_le_7875⟩ := log_parameter_lower_bound hL hβ hD hP hQ hE
  have h_le_5228 : ∀ k ≤ D + g, card (bounded_exponents_1 σ k) ≤ P := fun k hk => by
    rw [Fintype.card_coe, hP]
    exact (card_bounded_exponents_le k).trans ((Nat.pow_le_pow_left (show k + 1 ≤ D + g + 1 by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  let c : μ × bounded_exponents_1 σ (D + g) → ℤ := fun p => (b p.1).coeff p.2
  obtain ⟨N, w, lie_103, hN, hw, h_loc_21970⟩ := clear_rational_system_denominators (truncated_coefficient_matrix A D (D + g)) c (r := Q) (n := Q)
    (B := 2 ^ g) (by rw [Fintype.card_prod, hQ]; exact Nat.mul_le_mul (by omega) (h_le_5228 _ le_rfl))
    (by rw [Fintype.card_prod, hQ]; exact Nat.mul_le_mul (by omega) (h_le_5228 _ (by omega)))
    (fun p q => by
      simp only [truncated_coefficient_matrix, of_apply]
      split_ifs
      · exact nat_abs_coeff_le_of_unit_torus_bound (h_loc_23078 _ _) _
      · simp)
    (fun p => nat_abs_coeff_le_of_unit_torus_bound (hb _) _)
    ⟨fun q => (x' q.1).coeff q.2, by
      ext ⟨m, e⟩
      rw [← truncated_coefficient_matrix_map, ← coeff_eq_truncated_matrix_mul_vec, polynomial_of_coefficients_eq D x' h_arg_6227, h_loc_954, hx]
      simp [c, coeff_map]⟩
  simp only [← hE] at hN hw
  refine ⟨N, polynomial_of_bounded_coefficients D w, lie_103, h_le_6503.trans' hN, fun i => ⟨(total_degree_of_bounded_coefficients D w i).trans h_le_3096, ?_⟩, ?_⟩
  · have hsub : (polynomial_of_bounded_coefficients D w i).support ⊆ bounded_exponents_1 σ D := fun d hd => by
      rw [mem_support_iff, coeff_eq_zero_or_exists] at hd
      by_contra h
      exact hd (by simp [h])
    calc ∑ a ∈ (polynomial_of_bounded_coefficients D w i).support, ((polynomial_of_bounded_coefficients D w i).coeff a).natAbs
        ≤ ∑ a ∈ bounded_exponents_1 σ D, ((polynomial_of_bounded_coefficients D w i).coeff a).natAbs :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
      _ ≤ ∑ _a ∈ bounded_exponents_1 σ D, Q * (Q * (Q ! * E ^ Q * E)) :=
          Finset.sum_le_sum fun a ha => by simp only [coeff_eq_zero_or_exists, ha, ↓reduceDIte]; exact hw _
      _ ≤ P * (Q * (Q * (Q ! * E ^ Q * E))) := by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (by simpa using h_le_5228 D (by omega))
      _ ≤ G' g := h_le_7875
      _ ≤ 2 ^ G' g := (G' g).lt_two_pow_self.le
  · funext m
    ext e
    by_cases he : e ∈ bounded_exponents_1 σ (D + g)
    · rw [coeff_eq_truncated_matrix_mul_vec A D (D + g) w m ⟨e, he⟩, h_loc_21970]
      rw [Pi.smul_apply, Pi.smul_apply, coeff_smul]
      simp [c]
    · have hlt : D + g < ∑ i ∈ e.support, e i := by
        rw [mem_bounded_exponents_iff, not_le] at he
        exact he
      have hAx : ((A *ᵥ polynomial_of_bounded_coefficients D w) m).totalDegree ≤ D + g :=
        totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans (by
          have := (h_loc_23078 m i).1
          have := total_degree_of_bounded_coefficients D w i
          beta_reduce
          omega)
      rw [coeff_eq_zero_of_totalDegree_lt (hAx.trans_lt hlt), Pi.smul_apply, coeff_smul,
        coeff_eq_zero_of_totalDegree_lt (((hb m).1.trans (by omega)).trans_lt hlt), smul_zero]

end w_arith.number_field_absolute_value_condition_33
