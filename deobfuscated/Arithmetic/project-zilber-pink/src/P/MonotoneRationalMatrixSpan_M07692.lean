import Mathlib
import P.AnalyticParametrization_M78877

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.M.Pol_101
open Matrix

section h_arg_12661
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem abs_sum_mul_le_card_mul_sq {κ : Type} [Fintype κ] (a b : κ → ℤ) (B : ℕ) (ha : ∀ k, |a k| ≤ B)
    (hb : ∀ k, |b k| ≤ B) : |∑ k, a k * b k| ≤ ((Fintype.card κ * B * B : ℕ) : ℤ) := by
  calc |∑ k, a k * b k| ≤ ∑ k, |a k * b k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : κ, ((B : ℤ) * B) := by
        apply Finset.sum_le_sum; intro k _; rw [abs_mul]
        exact mul_le_mul (ha k) (hb k) (abs_nonneg _) (by positivity)
    _ = ((Fintype.card κ * B * B : ℕ) : ℤ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; push_cast; ring

def flatten_matrix_family (v : ι → Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n × Fin n) ι ℤ := fun exists_coordinate_slice_degree_lt_three i => v i exists_coordinate_slice_degree_lt_three.1 exists_coordinate_slice_degree_lt_three.2

def matrix_entry_pair (T : Matrix (Fin n) (Fin n) ℤ) : Fin n × Fin n → ℤ := fun exists_coordinate_slice_degree_lt_three => T exists_coordinate_slice_degree_lt_three.1 exists_coordinate_slice_degree_lt_three.2

theorem cast_mul_vec_rat {α β : Type} [Fintype β] (M : Matrix α β ℤ) (w : β → ℤ) :
    M.map (Int.cast : ℤ → ℚ) *ᵥ (fun i => (w i : ℚ)) = fun i => ((M *ᵥ w) i : ℚ) := by
  funext i
  simp [mulVec, dotProduct]

theorem bounded_coefficients_of_matrix_span (v : ι → Matrix (Fin n) (Fin n) ℤ) (T : Matrix (Fin n) (Fin n) ℤ) (B : ℕ)
    (wed_100 : ∀ i p q, |v i p q| ≤ B) (hT : ∀ p q, |T p q| ≤ B)
    (hli : LinearIndependent ℚ fun i => (v i).map (Int.cast : ℤ → ℚ))
    (hmem : T.map (Int.cast : ℤ → ℚ) ∈ Submodule.span ℚ (Set.range fun i => (v i).map (Int.cast : ℤ → ℚ))) :
    ∃ (d : ℤ) (N : ι → ℤ), d ≠ 0 ∧
      |d| ≤ (((Fintype.card ι).factorial * (n * n * B * B) ^ Fintype.card ι : ℕ) : ℤ) ∧
      (∀ i, |N i| ≤ (((Fintype.card ι).factorial * (n * n * B * B) ^ Fintype.card ι : ℕ) : ℤ)) ∧
      T.map (Int.cast : ℤ → ℚ) = ∑ i, ((N i : ℚ) / d) • (v i).map (Int.cast : ℤ → ℚ) := by
  classical
  set A : Matrix (Fin n × Fin n) ι ℤ := flatten_matrix_family v with hA
  set G : Matrix ι ι ℤ := Aᵀ * A with hG
  set y : ι → ℤ := Aᵀ *ᵥ matrix_entry_pair T with hy
  set local_transform_compatibility : Matrix (Fin n × Fin n) ι ℚ := A.map (Int.cast : ℤ → ℚ) with h_le_5948
  set lie_germ_condition : Matrix ι ι ℚ := G.map (Int.cast : ℤ → ℚ) with h_lt_377
  have h_mem_251 : lie_germ_condition = local_transform_compatibilityᵀ * local_transform_compatibility := by
    rw [h_lt_377, hG, h_le_5948]
    ext i j
    simp [Matrix.mul_apply]
  obtain ⟨x₀, hx₀⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hmem
  have h_loc_8838 : local_transform_compatibility *ᵥ x₀ = fun exists_coordinate_slice_degree_lt_three => (matrix_entry_pair T exists_coordinate_slice_degree_lt_three : ℚ) := by
    funext exists_coordinate_slice_degree_lt_three
    have := congrFun (congrFun hx₀ exists_coordinate_slice_degree_lt_three.1) exists_coordinate_slice_degree_lt_three.2
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at this
    rw [show ((matrix_entry_pair T exists_coordinate_slice_degree_lt_three : ℤ) : ℚ) = ((T exists_coordinate_slice_degree_lt_three.1 exists_coordinate_slice_degree_lt_three.2 : ℤ) : ℚ) from rfl, ← this]
    simp [h_le_5948, hA, flatten_matrix_family, mulVec, dotProduct, mul_comm]
  have h_inj_48 : ∀ x : ι → ℚ, local_transform_compatibility *ᵥ x = 0 → x = 0 := by
    intro x hx
    have h0 : ∑ i, x i • (v i).map (Int.cast : ℤ → ℚ) = 0 := by
      ext p q
      have := congrFun hx (p, q)
      simpa [h_le_5948, hA, flatten_matrix_family, mulVec, dotProduct, Matrix.sum_apply, mul_comm] using this
    funext i
    exact (Fintype.linearIndependent_iff.1 hli) x h0 i
  have h_inj_1 : ∀ x : ι → ℚ, lie_germ_condition *ᵥ x = 0 → x = 0 := by
    intro x hx
    apply h_inj_48
    have h1 : x ⬝ᵥ (lie_germ_condition *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
    rw [h_mem_251, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at h1
    exact dotProduct_self_eq_zero.1 h1
  have hdi_100 : lie_germ_condition.det = ((G.det : ℤ) : ℚ) := by
    rw [h_lt_377]
    exact (RingHom.map_det (Int.castRingHom ℚ) G).symm
  have hd : G.det ≠ 0 := by
    intro h0
    have : lie_germ_condition.det = 0 := by rw [hdi_100, h0, Int.cast_zero]
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 this
    exact hx0 (h_inj_1 x hx)
  have h_loc_1919 : ∀ i j, |G i j| ≤ ((n * n * B * B : ℕ) : ℤ) := by
    intro i j
    have h := abs_sum_mul_le_card_mul_sq (fun exists_coordinate_slice_degree_lt_three : Fin n × Fin n => A exists_coordinate_slice_degree_lt_three i) (fun exists_coordinate_slice_degree_lt_three => A exists_coordinate_slice_degree_lt_three j) B
      (fun exists_coordinate_slice_degree_lt_three => wed_100 i exists_coordinate_slice_degree_lt_three.1 exists_coordinate_slice_degree_lt_three.2) (fun exists_coordinate_slice_degree_lt_three => wed_100 j exists_coordinate_slice_degree_lt_three.1 exists_coordinate_slice_degree_lt_three.2)
    have e : G i j = ∑ exists_coordinate_slice_degree_lt_three : Fin n × Fin n, A exists_coordinate_slice_degree_lt_three i * A exists_coordinate_slice_degree_lt_three j := by simp [hG, Matrix.mul_apply]
    rw [e]; refine h.trans (le_of_eq ?_); simp [Fintype.card_prod, Fintype.card_fin]
  have hyb : ∀ i, |y i| ≤ ((n * n * B * B : ℕ) : ℤ) := by
    intro i
    have h := abs_sum_mul_le_card_mul_sq (fun exists_coordinate_slice_degree_lt_three : Fin n × Fin n => A exists_coordinate_slice_degree_lt_three i) (fun exists_coordinate_slice_degree_lt_three => matrix_entry_pair T exists_coordinate_slice_degree_lt_three) B
      (fun exists_coordinate_slice_degree_lt_three => wed_100 i exists_coordinate_slice_degree_lt_three.1 exists_coordinate_slice_degree_lt_three.2) (fun exists_coordinate_slice_degree_lt_three => hT exists_coordinate_slice_degree_lt_three.1 exists_coordinate_slice_degree_lt_three.2)
    have e : y i = ∑ exists_coordinate_slice_degree_lt_three : Fin n × Fin n, A exists_coordinate_slice_degree_lt_three i * matrix_entry_pair T exists_coordinate_slice_degree_lt_three := by simp [hy, mulVec, dotProduct]
    rw [e]; refine h.trans (le_of_eq ?_); simp [Fintype.card_prod, Fintype.card_fin]
  have dif_105 : ∀ M : Matrix ι ι ℤ, (∀ i j, |M i j| ≤ ((n * n * B * B : ℕ) : ℤ)) →
      |M.det| ≤ (((Fintype.card ι).factorial * (n * n * B * B) ^ Fintype.card ι : ℕ) : ℤ) := by
    intro M hM
    have h := Matrix.det_le (abv := AbsoluteValue.abs) hM
    simp only [AbsoluteValue.abs_apply, nsmul_eq_mul] at h
    refine h.trans (le_of_eq ?_); push_cast; ring
  have h_loc_11826 : lie_germ_condition *ᵥ x₀ = fun i => (y i : ℚ) := by
    rw [h_mem_251, ← mulVec_mulVec, h_loc_8838, hy, ← cast_mul_vec_rat, h_le_5948, Matrix.transpose_map]
  have h_loc_16502 : lie_germ_condition *ᵥ (fun i => (cramer G y i : ℚ)) = (G.det : ℚ) • fun i => (y i : ℚ) := by
    rw [h_lt_377, cast_mul_vec_rat, mulVec_cramer]
    funext i; simp
  have hme_100 : (fun i => (cramer G y i : ℚ)) = (G.det : ℚ) • x₀ := by
    have h : lie_germ_condition *ᵥ ((fun i => (cramer G y i : ℚ)) - (G.det : ℚ) • x₀) = 0 := by
      rw [mulVec_sub, mulVec_smul, h_loc_16502, h_loc_11826, sub_self]
    exact sub_eq_zero.1 (h_inj_1 _ h)
  have hd' : (G.det : ℚ) ≠ 0 := by exact_mod_cast hd
  have hx : ∀ i, x₀ i = (cramer G y i : ℚ) / G.det := by
    intro i
    have h := congrFun hme_100 i
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [eq_div_iff hd', h]; ring
  refine ⟨G.det, cramer G y, hd, dif_105 G h_loc_1919, ?_, ?_⟩
  · intro i
    rw [cramer_apply]
    apply dif_105
    intro a b
    rw [updateCol_apply]
    split_ifs
    · exact hyb a
    · exact h_loc_1919 a b
  · rw [← hx₀]
    exact Finset.sum_congr rfl fun i _ => by rw [hx i]

end h_arg_12661

section CMFieldProperties_1
variable {n : ℕ}

def rational_matrix_of_integral (γ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℚ := γ.1.map (Int.cast : ℤ → ℚ)

theorem integral_matrix_map_mul (a b : GL (Fin n) ℤ) : rational_matrix_of_integral (a * b) = rational_matrix_of_integral a * rational_matrix_of_integral b := by
  ext i j
  simp [rational_matrix_of_integral, Units.val_mul, Matrix.mul_apply]

theorem integer_matrix_map_one : rational_matrix_of_integral (1 : GL (Fin n) ℤ) = 1 := by
  simp [rational_matrix_of_integral]

theorem integer_matrix_map_injective_2 : Function.Injective (rational_matrix_of_integral (n := n)) := by
  intro a b h
  apply Units.ext
  ext i j
  have := congrFun (congrFun h i) j
  simpa [rational_matrix_of_integral] using this

def matrix_word_set (period_function_space : Set (GL (Fin n) ℤ)) (k : ℕ) : Set (GL (Fin n) ℤ) :=
  {γ | ∃ l : List (GL (Fin n) ℤ), (∀ g ∈ l, g ∈ period_function_space) ∧ l.length ≤ k ∧ l.prod = γ}

def rational_matrix_span (period_function_space : Set (GL (Fin n) ℤ)) (k : ℕ) : Submodule ℚ (Matrix (Fin n) (Fin n) ℚ) :=
  Submodule.span ℚ (rational_matrix_of_integral '' matrix_word_set period_function_space k)

variable (period_function_space : Set (GL (Fin n) ℤ))

theorem matrix_words_mono {k k' : ℕ} (h : k ≤ k') : matrix_word_set period_function_space k ⊆ matrix_word_set period_function_space k' := by
  rintro γ ⟨l, hl, hlen, rfl⟩
  exact ⟨l, hl, hlen.trans h, rfl⟩

theorem monotone_rational_matrix_span : Monotone (rational_matrix_span period_function_space) := fun _ _ h =>
  Submodule.span_mono (Set.image_mono (matrix_words_mono period_function_space h))

theorem span_le_comap_mul_left {g : GL (Fin n) ℤ} (hg : g ∈ period_function_space) (k : ℕ) :
    rational_matrix_span period_function_space k ≤ (rational_matrix_span period_function_space (k + 1)).comap (LinearMap.mulLeft ℚ (rational_matrix_of_integral g)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨γ, ⟨l, hl, hlen, rfl⟩, rfl⟩
  show rational_matrix_of_integral g * rational_matrix_of_integral l.prod ∈ rational_matrix_span period_function_space (k + 1)
  rw [← integral_matrix_map_mul]
  refine Submodule.subset_span ⟨g * l.prod, ⟨g :: l, ?_, by simpa using hlen, by simp⟩, rfl⟩
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hg
  · exact hl x hx

theorem span_stable_succ (k : ℕ) (h : rational_matrix_span period_function_space (k + 1) ≤ rational_matrix_span period_function_space k) : rational_matrix_span period_function_space (k + 2) ≤ rational_matrix_span period_function_space (k + 1) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨γ, ⟨l, hl, hlen, rfl⟩, rfl⟩
  cases l with
  | nil => exact Submodule.subset_span ⟨1, ⟨[], by simp, by simp, rfl⟩, rfl⟩
  | cons g l' =>
    have hg : g ∈ period_function_space := hl g (List.mem_cons_self ..)
    have hl' : ∀ x ∈ l', x ∈ period_function_space := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hlen' : l'.length ≤ k + 1 := by simpa using hlen
    have hm : rational_matrix_of_integral l'.prod ∈ rational_matrix_span period_function_space k := h (Submodule.subset_span ⟨l'.prod, ⟨l', hl', hlen', rfl⟩, rfl⟩)
    have := span_le_comap_mul_left period_function_space hg k hm
    simpa [List.prod_cons, integral_matrix_map_mul] using this

theorem span_le_of_stable (j : ℕ) (h : rational_matrix_span period_function_space (j + 1) ≤ rational_matrix_span period_function_space j) : ∀ m, j ≤ m → rational_matrix_span period_function_space m ≤ rational_matrix_span period_function_space j := by
  have hs : ∀ m, j ≤ m → rational_matrix_span period_function_space (m + 1) ≤ rational_matrix_span period_function_space m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact h
    | succ m _ ih => exact span_stable_succ period_function_space m ih
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (hs m hm).trans ih

theorem exists_span_stable : ∃ j ≤ n * n, rational_matrix_span period_function_space (j + 1) ≤ rational_matrix_span period_function_space j := by
  by_contra hc
  push_neg at hc
  have key : ∀ j, j ≤ n * n + 1 → j ≤ Module.finrank ℚ (rational_matrix_span period_function_space j) := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have hlt : rational_matrix_span period_function_space j < rational_matrix_span period_function_space (j + 1) :=
        lt_of_le_not_ge (monotone_rational_matrix_span period_function_space (Nat.le_succ j)) (hc j (by omega))
      have := Submodule.finrank_lt_finrank_of_lt hlt
      have := ih (by omega)
      omega
  have h1 := key (n * n + 1) le_rfl
  have h2 : Module.finrank ℚ (rational_matrix_span period_function_space (n * n + 1)) ≤ n * n := by
    have := Submodule.finrank_le (rational_matrix_span period_function_space (n * n + 1))
    simpa [Module.finrank_matrix] using this
  omega

theorem span_le_span_dim (m : ℕ) : rational_matrix_span period_function_space m ≤ rational_matrix_span period_function_space (n * n) := by
  obtain ⟨j, hj, h⟩ := exists_span_stable period_function_space
  rcases le_total m (n * n) with hm | hm
  · exact monotone_rational_matrix_span period_function_space hm
  · exact (span_le_of_stable period_function_space j h m (hj.trans hm)).trans (monotone_rational_matrix_span period_function_space hj)

def matrix_word_subgroup (hs : ∀ g ∈ period_function_space, g⁻¹ ∈ period_function_space) : Subgroup (GL (Fin n) ℤ) where
  carrier := {γ | ∃ l : List (GL (Fin n) ℤ), (∀ g ∈ l, g ∈ period_function_space) ∧ l.prod = γ}
  mul_mem' := by
    rintro _ _ ⟨l, hl, rfl⟩ ⟨l', hl', rfl⟩
    refine ⟨l ++ l', ?_, by simp⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hl x hx
    · exact hl' x hx
  one_mem' := ⟨[], by simp, rfl⟩
  inv_mem' := by
    rintro _ ⟨l, hl, rfl⟩
    refine ⟨(l.map (·⁻¹)).reverse, ?_, by simp [List.prod_inv_reverse]⟩
    intro x hx
    simp only [List.mem_reverse, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hs y (hl y hy)

theorem group_span_le_word_span (hs : ∀ g ∈ period_function_space, g⁻¹ ∈ period_function_space) :
    Submodule.span ℚ (rational_matrix_of_integral '' (Subgroup.closure period_function_space : Set (GL (Fin n) ℤ))) ≤ rational_matrix_span period_function_space (n * n) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨γ, hγ, rfl⟩
  have hc : Subgroup.closure period_function_space ≤ matrix_word_subgroup period_function_space hs :=
    (Subgroup.closure_le _).2 fun g hg => ⟨[g], by simpa using hg, by simp⟩
  obtain ⟨l, hl, rfl⟩ := hc hγ
  exact span_le_span_dim period_function_space l.length (Submodule.subset_span ⟨l.prod, ⟨l, hl, le_rfl, rfl⟩, rfl⟩)

theorem abs_list_prod_entry_le (b : ℕ) (l : List (GL (Fin n) ℤ)) (hl : ∀ g ∈ l, ∀ i j, |g.1 i j| ≤ b) :
    ∀ i j, |l.prod.1 i j| ≤ (((n * b + 1) ^ l.length : ℕ) : ℤ) := by
  induction l with
  | nil =>
    intro i j
    by_cases h : i = j <;> simp [h]
  | cons g l ih =>
    intro i j
    have ih' := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hg := hl g (List.mem_cons_self ..)
    rw [List.prod_cons, Units.val_mul, Matrix.mul_apply]
    calc |∑ r, g.1 i r * l.prod.1 r j| ≤ ∑ r, |g.1 i r * l.prod.1 r j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin n, ((b : ℤ) * (((n * b + 1) ^ l.length : ℕ) : ℤ)) := by
          apply Finset.sum_le_sum; intro r _; rw [abs_mul]
          exact mul_le_mul (hg i r) (ih' r j) (abs_nonneg _) (by positivity)
      _ ≤ (((n * b + 1) ^ (g :: l).length : ℕ) : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, List.length_cons, pow_succ]
          push_cast
          have : (0 : ℤ) ≤ ((n : ℤ) * b + 1) ^ l.length := by positivity
          nlinarith

end CMFieldProperties_1

section Core
variable {n : ℕ}

theorem bounded_matrix_word_expansion (period_function_space : Set (GL (Fin n) ℤ)) (hs : ∀ g ∈ period_function_space, g⁻¹ ∈ period_function_space) (b : ℕ)
    (hb : ∀ g ∈ period_function_space, ∀ i j, |g.1 i j| ≤ b) (T : Matrix (Fin n) (Fin n) ℤ) (B : ℕ)
    (hT : ∀ i j, |T i j| ≤ B) (hB : (n * b + 1) ^ (n * n) ≤ B)
    (hmem : T.map (Int.cast : ℤ → ℚ) ∈
      Submodule.span ℚ (rational_matrix_of_integral '' (Subgroup.closure period_function_space : Set (GL (Fin n) ℤ)))) :
    ∃ (s : Finset (GL (Fin n) ℤ)) (c : GL (Fin n) ℤ → ℚ), (∀ γ ∈ s, γ ∈ matrix_word_set period_function_space (n * n) ∧
      ∃ d N : ℤ, d ≠ 0 ∧ |d| ≤ (((n * n).factorial * (n * n * B * B + 1) ^ (n * n) : ℕ) : ℤ) ∧
        |N| ≤ (((n * n).factorial * (n * n * B * B + 1) ^ (n * n) : ℕ) : ℤ) ∧ c γ = (N : ℚ) / d) ∧
      T.map (Int.cast : ℤ → ℚ) = ∑ γ ∈ s, c γ • rational_matrix_of_integral γ := by
  classical
  have hW : T.map (Int.cast : ℤ → ℚ) ∈ rational_matrix_span period_function_space (n * n) := group_span_le_word_span period_function_space hs hmem
  obtain ⟨bs, hbs, hlo_136, hli⟩ := exists_linearIndependent ℚ (rational_matrix_of_integral '' matrix_word_set period_function_space (n * n))
  haveI : Finite bs := hli.finite
  letI : Fintype bs := Fintype.ofFinite bs
  have hch : ∀ m : bs, ∃ γ, γ ∈ matrix_word_set period_function_space (n * n) ∧ rational_matrix_of_integral γ = m.1 := fun m => hbs m.2
  choose e he1 intertwine_transformed_operator using hch
  have h_inj_73 : Function.Injective e := by
    intro m m' h
    apply Subtype.ext
    rw [← intertwine_transformed_operator m, ← intertwine_transformed_operator m', h]
  set v : bs → Matrix (Fin n) (Fin n) ℤ := fun m => (e m).1 with wed_100
  have h_le_85 : (fun m => (v m).map (Int.cast : ℤ → ℚ)) = ((↑) : bs → Matrix (Fin n) (Fin n) ℚ) := by
    funext m; exact intertwine_transformed_operator m
  have h_loc_17849 : LinearIndependent ℚ fun m => (v m).map (Int.cast : ℤ → ℚ) := by rw [h_le_85]; exact hli
  have h_loc_10001 : T.map (Int.cast : ℤ → ℚ) ∈ Submodule.span ℚ (Set.range fun m => (v m).map (Int.cast : ℤ → ℚ)) := by
    rw [h_le_85, Subtype.range_coe, hlo_136]; exact hW
  have hvb : ∀ m p q, |v m p q| ≤ B := by
    intro m p q
    obtain ⟨l, hl, hlen, hle⟩ := he1 m
    have h1 := abs_list_prod_entry_le b l (fun g hg => hb g (hl g hg)) p q
    rw [hle] at h1
    have h2 : (n * b + 1) ^ l.length ≤ (n * b + 1) ^ (n * n) := Nat.pow_le_pow_right (by omega) hlen
    calc |v m p q| ≤ (((n * b + 1) ^ l.length : ℕ) : ℤ) := h1
      _ ≤ (B : ℤ) := by exact_mod_cast h2.trans hB
  obtain ⟨d, N, hd, hdb, h_le_2509, hrep⟩ := bounded_coefficients_of_matrix_span v T B hvb hT h_loc_17849 h_loc_10001
  have hk : Fintype.card bs ≤ n * n := by
    have := hli.fintype_card_le_finrank
    simpa [Module.finrank_matrix] using this
  have hH : (Fintype.card bs).factorial * (n * n * B * B) ^ Fintype.card bs ≤
      (n * n).factorial * (n * n * B * B + 1) ^ (n * n) := by
    apply Nat.mul_le_mul (Nat.factorial_le hk)
    calc (n * n * B * B) ^ Fintype.card bs ≤ (n * n * B * B + 1) ^ Fintype.card bs :=
          Nat.pow_le_pow_left (Nat.le_succ _) _
      _ ≤ (n * n * B * B + 1) ^ (n * n) := Nat.pow_le_pow_right (Nat.succ_pos _) hk
  have h_le_7456 : (((Fintype.card bs).factorial * (n * n * B * B) ^ Fintype.card bs : ℕ) : ℤ) ≤
      (((n * n).factorial * (n * n * B * B + 1) ^ (n * n) : ℕ) : ℤ) := by exact_mod_cast hH
  let c : GL (Fin n) ℤ → ℚ := fun γ => if h : ∃ m, e m = γ then (N h.choose : ℚ) / d else 0
  have hce : ∀ m, c (e m) = (N m : ℚ) / d := by
    intro m
    have h : ∃ m', e m' = e m := ⟨m, rfl⟩
    simp only [c, dif_pos h]
    rw [h_inj_73 h.choose_spec]
  refine ⟨Finset.univ.image e, c, ?_, ?_⟩
  · intro γ hγ
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 hγ
    exact ⟨he1 m, d, N m, hd, hdb.trans h_le_7456, (h_le_2509 m).trans h_le_7456, hce m⟩
  · rw [Finset.sum_image fun x _ y _ h => h_inj_73 h, hrep]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hce m, show (v m).map (Int.cast : ℤ → ℚ) = rational_matrix_of_integral (e m) from rfl]

end Core

section Num

theorem two_pow_le_ack_three (z : ℕ) : 2 ^ z ≤ ack 3 z := by
  rw [ack_three]
  have h1 : 2 ^ (z + 3) = 8 * 2 ^ z := by ring
  have h2 : 1 ≤ 2 ^ z := Nat.one_le_two_pow
  omega

theorem quadratic_le_two_pow (x : ℕ) (hx : 10 ≤ x) : 3 * (x * x + 1) + 2 ≤ 2 ^ x := by
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ x hx ih =>
    rw [pow_succ]
    nlinarith

theorem matrix_bound_le_iterated_ack (x : ℕ) (hx : 10 ≤ x) :
    (x * x).factorial * (x * x * ((x * x + 1) ^ (x * x)) * ((x * x + 1) ^ (x * x)) + 1) ^ (x * x) ≤
      ack 3 (ack 3 (ack 3 x)) := by
  set y := x * x + 1 with hy
  set B := y ^ (x * x) with hB
  have hy1 : 1 ≤ y := by omega
  have hxy : x * x ≤ y := by omega
  have hB1 : 1 ≤ B := Nat.one_le_pow _ _ hy1
  have h_loc_8880 : B ≤ y ^ y := Nat.pow_le_pow_right hy1 hxy
  have h1 : x * x * B * B + 1 ≤ y ^ (2 * y + 1) := by
    have : x * x * B * B + 1 ≤ y * B * B := by
      have : 1 ≤ B * B := Nat.one_le_iff_ne_zero.2 (by positivity)
      nlinarith
    calc x * x * B * B + 1 ≤ y * B * B := this
      _ ≤ y * y ^ y * y ^ y := by gcongr
      _ = y ^ (2 * y + 1) := by ring
  have h2 : (x * x * B * B + 1) ^ (x * x) ≤ y ^ ((2 * y + 1) * y) := by
    calc (x * x * B * B + 1) ^ (x * x) ≤ (y ^ (2 * y + 1)) ^ (x * x) := Nat.pow_le_pow_left h1 _
      _ ≤ (y ^ (2 * y + 1)) ^ y := Nat.pow_le_pow_right (Nat.one_le_pow _ _ hy1) hxy
      _ = y ^ ((2 * y + 1) * y) := by rw [← pow_mul]
  have h3 : (x * x).factorial ≤ y ^ y :=
    (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left hxy _).trans (Nat.pow_le_pow_right hy1 hxy))
  have h4 : (x * x).factorial * (x * x * B * B + 1) ^ (x * x) ≤ y ^ (y + (2 * y + 1) * y) := by
    rw [pow_add]; exact Nat.mul_le_mul h3 h2
  have h5 : y ^ (y + (2 * y + 1) * y) ≤ 2 ^ (y * (y + (2 * y + 1) * y)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
  have abv_100 : y * (y + (2 * y + 1) * y) ≤ 2 ^ (3 * y + 2) := by
    have h_loc_7969 : y ≤ 2 ^ y := (Nat.lt_two_pow_self).le
    have : y * (y + (2 * y + 1) * y) ≤ 4 * (y * y * y) := by nlinarith
    calc y * (y + (2 * y + 1) * y) ≤ 4 * (y * y * y) := this
      _ ≤ 4 * (2 ^ y * 2 ^ y * 2 ^ y) := by gcongr
      _ = 2 ^ (3 * y + 2) := by ring
  have h7 : 3 * y + 2 ≤ 2 ^ x := quadratic_le_two_pow x hx
  calc (x * x).factorial * (x * x * B * B + 1) ^ (x * x) ≤ 2 ^ (y * (y + (2 * y + 1) * y)) := h4.trans h5
    _ ≤ 2 ^ (2 ^ (2 ^ x)) := Nat.pow_le_pow_right (by norm_num)
        (abv_100.trans (Nat.pow_le_pow_right (by norm_num) h7))
    _ ≤ ack 3 (ack 3 (ack 3 x)) := by
        refine (two_pow_le_ack_three _).trans (ack_mono_right 3 ?_)
        refine (Nat.pow_le_pow_right (by norm_num) (two_pow_le_ack_three x)).trans ?_
        exact two_pow_le_ack_three _

end Num

section Final

theorem bounded_rational_of_div_int (K : ℕ) (d N : ℤ) (hd : d ≠ 0) (h_loc_1026 : |d| ≤ K) (analytic_extension_condition_14 : |N| ≤ K) (hK : 1 ≤ K) :
    is_dependent_over_set K ((N : ℚ) / d) := by
  refine ⟨Polynomial.C d * Polynomial.X - Polynomial.C N, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun P => Polynomial.coeff P 1) h
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h1
    simp at h1
    exact hd h1
  · have : (Polynomial.C d * Polynomial.X - Polynomial.C N).natDegree ≤ 1 := by compute_degree
    omega
  · intro i
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    split_ifs with h1 h0
    · exact absurd (h1.symm.trans h0) (by norm_num)
    · simpa using h_loc_1026
    · simpa using analytic_extension_condition_14
    · simp
  · have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C]
    simp only [algebraMap_int_eq, eq_intCast]
    field_simp
    simp

theorem iterated_ack_le_growth (x : ℕ) : ack 3 (ack 3 (ack 3 x)) ≤ A 9 x := by
  have local_valuation_transfer_of_variable_family : id ≤ ack 6 := fun y => (lt_ack_right 6 y).le
  have hm : Monotone (ack 6) := ack_mono_right 6
  have h3 : ack 3 (ack 3 (ack 3 x)) ≤ (ack 6)^[3] x := by
    show ack 3 (ack 3 (ack 3 x)) ≤ ack 6 (ack 6 (ack 6 x))
    calc ack 3 (ack 3 (ack 3 x)) ≤ ack 6 (ack 3 (ack 3 x)) := ack_mono_left _ (by norm_num)
      _ ≤ ack 6 (ack 6 (ack 3 x)) := hm (ack_mono_left _ (by norm_num))
      _ ≤ ack 6 (ack 6 (ack 6 x)) := hm (hm (ack_mono_left _ (by norm_num)))
  have e : (ack 6)^[9] x = (ack 6)^[3] ((ack 6)^[6] x) := by rw [← Function.iterate_add_apply]
  unfold A; rw [e]
  exact h3.trans (hm.iterate 3 (Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 6 x))

theorem le_graded_fraction_bound {F : ℕ → ℕ} (g : GradedFractionGenerators F) (y : ℕ) : y ≤ F y := by
  have local_valuation_transfer_of_variable_family : id ≤ ack 6 := fun y => (lt_ack_right 6 y).le
  exact (Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 9 y).trans (g.le y)

theorem comp_self_le_iteration {F : ℕ → ℕ} (g : GradedFractionGenerators F) (R : ℕ) : F (F R) ≤ mem_succ_of_bounded_iteration F R := by
  have local_valuation_transfer_of_variable_family : id ≤ F := fun y => le_graded_fraction_bound g y
  have e : F^[99] R = F^[97] (F^[2] R) := by rw [← Function.iterate_add_apply]
  unfold mem_succ_of_bounded_iteration; rw [e]
  exact Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 97 _

theorem submodule_bound_mono (F G : ℕ → ℕ) (g : GradedFractionGenerators F) (hG : ∀ R, mem_succ_of_bounded_iteration F R ≤ G R) (red : valuation_reduction_principle F)
    (padic_complex_valuation_partial_deriv : finite_scale_index.IntegralValuations.scale_valuation_extension_condition) : scale_valuation_extension_condition G := by
  intro D M R hSd h_loc_24748 hTi i
  obtain ⟨contains_special_linear_2, h_loc_5159, hy⟩ := hSd
  obtain ⟨hn, hc⟩ := h_loc_5159
  have gen := (red D R ⟨contains_special_linear_2, ⟨hn, hc⟩, hy⟩).2.2 M h_loc_24748.1 h_loc_24748.2.2
  have h_loc_15028 : R ≤ F R := le_graded_fraction_bound g R
  have h_ne_zero_906 : 10 ≤ F R := by unfold ContainsSpecialLinear_1 at contains_special_linear_2; omega
  have hnx : D.n ≤ F R := hn.trans h_loc_15028
  let period_function_space : Set (finite_scale_index.matrix_transformation_group D.n) := {γ | γ ∈ D.norm_kronecker_eq_mul M ∧ Adj_101 (F R) γ}
  have hs : ∀ g ∈ period_function_space, g⁻¹ ∈ period_function_space := fun g hg =>
    ⟨inv_mem hg.1, fun a b => ⟨(hg.2 a b).2, by simpa using (hg.2 a b).1⟩⟩
  have hb : ∀ g ∈ period_function_space, ∀ a b, |g.1 a b| ≤ F R := fun g hg a b => (hg.2 a b).1
  have hT' : finite_scale_index.ad D.L ℚ (Pi.single i 1) = (D.L.c i).map (Int.cast : ℤ → ℚ) := by
    first
    | simp [finite_scale_index.ad, Pi.single_apply]
    | (unfold finite_scale_index.ad; simp [Pi.single_apply])
  have hmem : (D.L.c i).map (Int.cast : ℤ → ℚ) ∈
      Submodule.span ℚ (rational_matrix_of_integral '' (Subgroup.closure period_function_space : Set (finite_scale_index.matrix_transformation_group D.n))) := by
    rw [← hT']
    refine Submodule.span_mono ?_ (padic_complex_valuation_partial_deriv D M h_loc_24748.1 h_loc_24748.2.1 hTi (Pi.single i 1))
    first
    | exact Set.image_mono fun γ hγ => gen.1 hγ
    | (rintro _ ⟨γ, hγ, rfl⟩; exact ⟨γ, gen.1 hγ, rfl⟩)
  have hxx : F R ≤ F R * F R + 1 := by nlinarith
  have h_loc_19369 : F R * F R + 1 ≤ (F R * F R + 1) ^ (F R * F R) :=
    Nat.le_self_pow (by positivity) _
  have hle_123 : ∀ p q, |D.L.c i p q| ≤ (((F R * F R + 1) ^ (F R * F R) : ℕ) : ℤ) := by
    intro p q
    have h1 : R ≤ (F R * F R + 1) ^ (F R * F R) := h_loc_15028.trans (hxx.trans h_loc_19369)
    exact (hc i p q).trans (by exact_mod_cast h1)
  have h_loc_7283 : (D.n * F R + 1) ^ (D.n * D.n) ≤ (F R * F R + 1) ^ (F R * F R) := by
    have h1 : D.n * F R + 1 ≤ F R * F R + 1 := by have := Nat.mul_le_mul_right (F R) hnx; omega
    have h2 : D.n * D.n ≤ F R * F R := Nat.mul_le_mul hnx hnx
    exact (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by omega) h2)
  obtain ⟨s, c, aev_102, heq⟩ := bounded_matrix_word_expansion period_function_space hs (F R) hb (D.L.c i) _ hle_123 h_loc_7283 hmem
  set PolarizedPeriodData := (F R * F R + 1) ^ (F R * F R) with h_arg_14801
  have hH : (D.n * D.n).factorial * (D.n * D.n * PolarizedPeriodData * PolarizedPeriodData + 1) ^ (D.n * D.n) ≤ G R := by
    have h2 : D.n * D.n ≤ F R * F R := Nat.mul_le_mul hnx hnx
    have h3 : D.n * D.n * PolarizedPeriodData * PolarizedPeriodData + 1 ≤ F R * F R * PolarizedPeriodData * PolarizedPeriodData + 1 := by
      have := Nat.mul_le_mul_right PolarizedPeriodData (Nat.mul_le_mul_right PolarizedPeriodData h2); omega
    calc (D.n * D.n).factorial * (D.n * D.n * PolarizedPeriodData * PolarizedPeriodData + 1) ^ (D.n * D.n)
        ≤ (F R * F R).factorial * (F R * F R * PolarizedPeriodData * PolarizedPeriodData + 1) ^ (F R * F R) :=
          Nat.mul_le_mul (Nat.factorial_le h2)
            ((Nat.pow_le_pow_left h3 _).trans (Nat.pow_le_pow_right (by omega) h2))
      _ ≤ ack 3 (ack 3 (ack 3 (F R))) := matrix_bound_le_iterated_ack (F R) h_ne_zero_906
      _ ≤ A 9 (F R) := iterated_ack_le_growth (F R)
      _ ≤ F (F R) := g.le (F R)
      _ ≤ mem_succ_of_bounded_iteration F R := comp_self_le_iteration g R
      _ ≤ G R := hG R
  have hle_101 : 1 ≤ (D.n * D.n).factorial * (D.n * D.n * PolarizedPeriodData * PolarizedPeriodData + 1) ^ (D.n * D.n) :=
    Nat.mul_pos (Nat.factorial_pos _) (pow_pos (Nat.succ_pos _) _)
  refine ⟨s, c, fun γ hγ => ?_, ?_⟩
  · obtain ⟨⟨l, hl, _, rfl⟩, d, N, hd, hdb, h_le_2509, h_lt_820⟩ := aev_102 γ hγ
    refine ⟨(D.norm_kronecker_eq_mul M).list_prod_mem fun g hg => (hl g hg).1, ?_⟩
    rw [h_lt_820]
    have h_loc_9833 : ((((D.n * D.n).factorial * (D.n * D.n * PolarizedPeriodData * PolarizedPeriodData + 1) ^ (D.n * D.n) : ℕ) : ℤ)) ≤ (G R : ℤ) := by
      exact_mod_cast hH
    exact bounded_rational_of_div_int (G R) d N hd (hdb.trans h_loc_9833) (h_le_2509.trans h_loc_9833) (hle_101.trans hH)
  · rw [hT', heq]
    rfl

theorem submodule_bound_iteration (F : ℕ → ℕ) (g : GradedFractionGenerators F) (red : valuation_reduction_principle F) (padic_complex_valuation_partial_deriv : finite_scale_index.IntegralValuations.scale_valuation_extension_condition) : scale_valuation_extension_condition (mem_succ_of_bounded_iteration F) :=
  submodule_bound_mono F (mem_succ_of_bounded_iteration F) g (fun _ => le_rfl) red padic_complex_valuation_partial_deriv

end Final

end PolynomialMethods.M.Pol_101
