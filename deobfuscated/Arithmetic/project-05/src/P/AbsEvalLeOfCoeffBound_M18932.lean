module
public import P.IdealHeightCondition_M76318

@[expose] public section

noncomputable section

namespace Corollaries_1.power_nonresonance

open Polynomial Finset

variable {n : ℕ}

private theorem card_icc_head_tail (a b : Fin (n + 1) → ℤ) :
    #(Icc a b) = #(Icc (a 0) (b 0)) * #(Icc (Fin.tail a) (Fin.tail b)) := by
  simp only [Pi.card_Icc, Fin.prod_univ_succ, Fin.tail]

open Classical in
private theorem card_filter_box_le_sum_fibers (a b : Fin (n + 1) → ℤ) (P : ℤ → (Fin n → ℤ) → Prop) :
    #{x ∈ Icc a b | P (x 0) (Fin.tail x)} ≤
      ∑ y ∈ Icc (Fin.tail a) (Fin.tail b), #{t ∈ Icc (a 0) (b 0) | P t y} := by
  calc #{x ∈ Icc a b | P (x 0) (Fin.tail x)}
      ≤ #((Icc (Fin.tail a) (Fin.tail b)).biUnion fun y =>
          ({t ∈ Icc (a 0) (b 0) | P t y}).image fun t => (Fin.cons t y : Fin (n + 1) → ℤ)) := by
        apply card_le_card
        intro x hx
        rw [mem_filter, mem_Icc] at hx
        obtain ⟨⟨hax, hxb⟩, hP⟩ := hx
        rw [mem_biUnion]
        refine ⟨Fin.tail x, ?_, ?_⟩
        · rw [mem_Icc]
          exact ⟨fun i => hax i.succ, fun i => hxb i.succ⟩
        · rw [mem_image]
          refine ⟨x 0, ?_, Fin.cons_self_tail x⟩
          rw [mem_filter, mem_Icc]
          exact ⟨⟨hax 0, hxb 0⟩, hP⟩
    _ ≤ ∑ y ∈ Icc (Fin.tail a) (Fin.tail b),
          #(({t ∈ Icc (a 0) (b 0) | P t y}).image fun t => (Fin.cons t y : Fin (n + 1) → ℤ)) :=
        card_biUnion_le
    _ ≤ _ := sum_le_sum fun y _ => card_image_le

open Classical in
private theorem card_filter_tail_le (a b : Fin (n + 1) → ℤ) (Q : (Fin n → ℤ) → Prop) :
    #{x ∈ Icc a b | Q (Fin.tail x)} ≤
      #(Icc (a 0) (b 0)) * #{y ∈ Icc (Fin.tail a) (Fin.tail b) | Q y} := by
  calc #{x ∈ Icc a b | Q (Fin.tail x)}
      ≤ #(({y ∈ Icc (Fin.tail a) (Fin.tail b) | Q y}).biUnion fun y =>
          (Icc (a 0) (b 0)).image fun t => (Fin.cons t y : Fin (n + 1) → ℤ)) := by
        apply card_le_card
        intro x hx
        rw [mem_filter, mem_Icc] at hx
        obtain ⟨⟨hax, hxb⟩, hQ⟩ := hx
        rw [mem_biUnion]
        refine ⟨Fin.tail x, ?_, ?_⟩
        · rw [mem_filter, mem_Icc]
          exact ⟨⟨fun i => hax i.succ, fun i => hxb i.succ⟩, hQ⟩
        · rw [mem_image]
          exact ⟨x 0, mem_Icc.2 ⟨hax 0, hxb 0⟩, Fin.cons_self_tail x⟩
    _ ≤ ∑ y ∈ {y ∈ Icc (Fin.tail a) (Fin.tail b) | Q y},
          #((Icc (a 0) (b 0)).image fun t => (Fin.cons t y : Fin (n + 1) → ℤ)) :=
        card_biUnion_le
    _ ≤ ∑ y ∈ {y ∈ Icc (Fin.tail a) (Fin.tail b) | Q y}, #(Icc (a 0) (b 0)) :=
        sum_le_sum fun y _ => card_image_le
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

open Classical in
private theorem card_filter_le_sum_four {α : Type*} (s : Finset α) (P P₁ P₂ P₃ P₄ : α → Prop)
    (h : ∀ x ∈ s, P x → ((P₁ x ∨ P₂ x) ∨ P₃ x) ∨ P₄ x) :
    #{x ∈ s | P x} ≤ #{x ∈ s | P₁ x} + #{x ∈ s | P₂ x} + #{x ∈ s | P₃ x} + #{x ∈ s | P₄ x} := by
  calc #{x ∈ s | P x}
      ≤ #({x ∈ s | P₁ x} ∪ {x ∈ s | P₂ x} ∪ {x ∈ s | P₃ x} ∪ {x ∈ s | P₄ x}) := by
        apply card_le_card
        intro x hx
        rw [mem_filter] at hx
        simp only [mem_union, mem_filter]
        rcases h x hx.1 hx.2 with ((h | h) | h) | h
        · exact Or.inl (Or.inl (Or.inl ⟨hx.1, h⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hx.1, h⟩))
        · exact Or.inl (Or.inr ⟨hx.1, h⟩)
        · exact Or.inr ⟨hx.1, h⟩
    _ ≤ _ := by
      refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact card_union_le _ _

private theorem abs_eval_le_of_coeff_bound_1 (P : MvPolynomial (Fin n) ℤ) (y : Fin n → ℤ) {X : ℝ} (hX : 1 ≤ X)
    (hy : ∀ i, |(y i : ℝ)| ≤ X) :
    |(MvPolynomial.eval y P : ℝ)| ≤
      (∑ m ∈ P.support, |(P.coeff m : ℝ)|) * X ^ P.totalDegree := by
  rw [MvPolynomial.eval_eq', sum_mul]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
  rw [abs_mul]
  gcongr
  rw [abs_prod]
  calc ∏ i, |(y i : ℝ) ^ m i| ≤ ∏ i, X ^ m i := by
        gcongr with i
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hy i) _
    _ = X ^ ∑ i, m i := by rw [prod_pow_eq_pow_sum]
    _ ≤ X ^ P.totalDegree := by
        apply pow_le_pow_right₀ hX
        have := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

private theorem card_support_le_of_homogeneous (P : MvPolynomial (Fin n) ℤ) {e : ℕ} (hP : P.totalDegree ≤ e) :
    #P.support ≤ (e + 1) ^ n := by
  classical
  have hsub : P.support ⊆ (Fintype.piFinset fun _ : Fin n => range (e + 1)).image
      (Finsupp.equivFunOnFinite.symm) := by
    intro m hm
    rw [mem_image]
    refine ⟨⇑m, ?_, Finsupp.equivFunOnFinite_symm_coe m⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [mem_range]
    have h1 := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
    have h2 : m i ≤ ∑ j, m j := single_le_sum (fun j _ => Nat.zero_le (m j)) (mem_univ i)
    omega
  calc #P.support ≤ #((Fintype.piFinset fun _ : Fin n => range (e + 1)).image
        (Finsupp.equivFunOnFinite.symm)) := card_le_card hsub
    _ ≤ #(Fintype.piFinset fun _ : Fin n => range (e + 1)) := card_image_le
    _ = (e + 1) ^ n := by simp [Fintype.card_piFinset]

private theorem abs_eval_mv_polynomial_le (P : MvPolynomial (Fin n) ℤ) {e K : ℕ} (hP : UniformBasisBound e K P)
    (y : Fin n → ℤ) {X : ℝ} (hX : 1 ≤ X) (hy : ∀ i, |(y i : ℝ)| ≤ X) :
    |(MvPolynomial.eval y P : ℝ)| ≤ ((e : ℝ) + 1) ^ n * K * X ^ e := by
  refine (abs_eval_le_of_coeff_bound_1 P y hX hy).trans ?_
  have hsum : ∑ m ∈ P.support, |(P.coeff m : ℝ)| ≤ #P.support * (K : ℝ) := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun m _ => ?_
    exact_mod_cast hP.2 m
  have hcard : (#P.support : ℝ) ≤ ((e : ℝ) + 1) ^ n := by
    exact_mod_cast card_support_le_of_homogeneous P hP.1
  calc (∑ m ∈ P.support, |(P.coeff m : ℝ)|) * X ^ P.totalDegree
      ≤ (#P.support * (K : ℝ)) * X ^ e :=
        mul_le_mul hsum (pow_le_pow_right₀ hX hP.1) (by positivity) (by positivity)
    _ ≤ ((e : ℝ) + 1) ^ n * K * X ^ e := by gcongr

private theorem uniform_basis_bound_rename {σ τ : Type*} {f : σ → τ} (hf : Function.Injective f) {e K : ℕ}
    {P : MvPolynomial σ ℤ} (hP : UniformBasisBound e K P) : UniformBasisBound e K (MvPolynomial.rename f P) := by
  refine ⟨(MvPolynomial.totalDegree_rename_le f P).trans hP.1, fun s => ?_⟩
  by_cases h : (MvPolynomial.rename f P).coeff s = 0
  · rw [h, abs_zero]
    exact Int.natCast_nonneg K
  · obtain ⟨u, rfl, -⟩ := MvPolynomial.coeff_rename_ne_zero f P s h
    rw [MvPolynomial.coeff_rename_mapDomain f hf]
    exact hP.2 u

private theorem UniformBasisBound.uniform_basis_bound_mono {σ : Type*} {e e' K K' : ℕ} {P : MvPolynomial σ ℤ}
    (hP : UniformBasisBound e K P) (he : e ≤ e') (hK : K ≤ K') : UniformBasisBound e' K' P :=
  ⟨hP.1.trans he, fun s => (hP.2 s).trans (by exact_mod_cast hK)⟩

private theorem uniform_basis_bound_coeff {e K : ℕ} {G : MvPolynomial (Fin (n + 1)) ℤ}
    (hG : UniformBasisBound e K G) (i : ℕ) : UniformBasisBound e K ((MvPolynomial.finSuccEquiv ℤ n G).coeff i) := by
  refine ⟨?_, fun m => ?_⟩
  · by_cases h : (MvPolynomial.finSuccEquiv ℤ n G).coeff i = 0
    · rw [h, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le e
    · have := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le G i h
      have := hG.1
      omega
  · rw [MvPolynomial.finSuccEquiv_coeff_coeff]
    exact hG.2 _

private theorem le_number_field_bound (e K : ℕ) : K ≤ coefficient_height_bound_2 n e K := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · exact Nat.zero_le _
  unfold coefficient_height_bound_2 polynomial_height_cutoff_2
  have h1 : 1 ≤ (e + 1) ^ n := Nat.one_le_pow _ _ (Nat.succ_pos e)
  have h2 : 1 ≤ ((2 * e + 1) * (2 * e * e + 1) ^ n * (e + 1) * K) ^ (2 * e + 1) :=
    Nat.one_le_pow _ _ (by positivity)
  calc K = 1 * K * 1 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h2

private theorem summands_le_four_term_sum {A B C D z : ℕ} (h : z = A + B + C + D) :
    A ≤ z ∧ B ≤ z ∧ C ≤ z ∧ D ≤ z := by
  omega

private theorem summands_le_six_term_sum {A B C D E G z : ℕ} (h : z = A + B + C + D + E + G) :
    A ≤ z ∧ B ≤ z ∧ C ≤ z ∧ D ≤ z ∧ E ≤ z ∧ G ≤ z := by
  omega

private theorem add_one_rpow_le {X η : ℝ} (hX : 0 ≤ X) (hlt_103 : 0 ≤ η) (h_le_3447 : η ≤ 1) :
    (X + 1) ^ η ≤ X ^ η + 1 := by
  have h := NNReal.coe_le_coe.2 (NNReal.rpow_add_le_add_rpow (Real.toNNReal X) 1 hlt_103 h_le_3447)
  simpa only [NNReal.coe_rpow, NNReal.coe_add, Real.coe_toNNReal _ hX, NNReal.coe_one,
    Real.one_rpow] using h

theorem dedekind_basis_bound : number_field_prime_condition_4 := by
  classical
  intro C h_arg_11120 h_loc_6431 h_loc_8099 h_loc_3615 n h_mem_563 F hF e H hsize a b X hX lo hi hB
  obtain ⟨c, F₁, rfl, hc, hF₁, hcF, hprim, aev_102, hsF⟩ := h_loc_8099 n F e H hF hsize
  have hT : iterated_elimination_bound C (n + 1) e H a b =
      iterated_elimination_bound C n e (uniform_basis_polynomial_height_bound (n + 1) e H) a (4 * b + 3) +
      elimination_step_bound (n + 1) 2 e (uniform_basis_polynomial_height_bound (n + 1) e H) a (recursive_elimination_bound (n + 1) e H a b) +
      elimination_step_bound (n + 1) 2 (exponent_degree_bound e) (coefficient_height_bound_2 n e (uniform_basis_polynomial_height_bound (n + 1) e H)) a
        (recursive_elimination_bound (n + 1) e H a b) +
      multivariate_growth_bound C e (e + 1) a (4 * b + 3) (recursive_elimination_bound (n + 1) e H a b) +
      (e + 1) ^ (n + 1) * uniform_basis_polynomial_height_bound (n + 1) e H + 2 := by
    rw [iterated_elimination_bound]
  have hL : recursive_elimination_bound (n + 1) e H a b =
      recursive_elimination_bound n e (uniform_basis_polynomial_height_bound (n + 1) e H) a (4 * b + 3) +
      4 * (b + 1) * exponent_growth_step (n + 1) 2 e (uniform_basis_polynomial_height_bound (n + 1) e H) a +
      4 * (b + 1) * exponent_growth_step (n + 1) 2 (exponent_degree_bound e)
        (coefficient_height_bound_2 n e (uniform_basis_polynomial_height_bound (n + 1) e H)) a +
      rank_degree_bound e (4 * b + 3) := by
    rw [recursive_elimination_bound]
  unfold integer_pair_poly_bound
  obtain ⟨z, hz⟩ : ∃ z, recursive_elimination_bound (n + 1) e H a b = z := ⟨_, rfl⟩
  obtain ⟨transform_lift_condition_1, h_loc_6203⟩ : ∃ transform_lift_condition_1, uniform_basis_polynomial_height_bound (n + 1) e H = transform_lift_condition_1 := ⟨_, rfl⟩
  rw [hz] at hT hL ⊢
  rw [h_loc_6203] at hT hL aev_102 hsF
  obtain ⟨U, V, D, -, hUV, hDF, h_loc_15195⟩ := h_loc_3615 n F₁ e transform_lift_condition_1 hF₁ hprim hsF
  obtain ⟨hX₁, hX₂, hX₃, h_loc_7540, h_arg_1695, -⟩ := summands_le_six_term_sum hT
  obtain ⟨hz₁, hz₂, h_loc_12964, h_arg_7013⟩ := summands_le_four_term_sum hL
  have h_loc_732 : ∀ m : ℕ, m ≤ iterated_elimination_bound C (n + 1) e H a b → (m : ℝ) ≤ X :=
    fun m hm => le_trans (by exact_mod_cast hm) hX
  have hX2 : (2 : ℝ) ≤ X := h_loc_732 2 (by omega)
  have h_le_6741 : ((e : ℝ) + 1) ^ n * transform_lift_condition_1 ≤ X := by
    have h : (e + 1) ^ n * transform_lift_condition_1 ≤ iterated_elimination_bound C (n + 1) e H a b :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos e) (Nat.le_succ n))).trans h_arg_1695
    exact_mod_cast h_loc_732 _ h
  have dedekind_valuation : 1 ≤ rank_degree_bound e (4 * b + 3) := by
    unfold rank_degree_bound
    exact Nat.succ_le_of_lt (by positivity)
  have coordinate_height_bound_one : 1 ≤ z := dedekind_valuation.trans h_arg_7013
  have hzpos : (0 : ℝ) < z := by exact_mod_cast coordinate_height_bound_one
  have hB0 : (0 : ℝ) ≤ #(Icc lo hi) := Nat.cast_nonneg _
  have h_loc_15306 : (((4 * b + 3 : ℕ) : ℝ) + 1) = 4 * ((b : ℝ) + 1) := by push_cast; ring
  have hBc : (#(Icc lo hi) : ℝ) = #(Icc (lo 0) (hi 0)) * #(Icc (Fin.tail lo) (Fin.tail hi)) := by
    exact_mod_cast card_icc_head_tail lo hi
  have hBt : integer_vector_approximation X (1 / ((a : ℝ) + 1)) (Fin.tail lo) (Fin.tail hi) := fun i => hB i.succ
  have hS₁ : (#{x ∈ Icc lo hi | ∃ p : ℕ, p.Prime ∧ z < p ∧
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.tail x) c} : ℝ) ≤
        #(Icc lo hi) / (4 * ((b : ℝ) + 1)) := by
    have h := h_mem_563 c hc e transform_lift_condition_1 aev_102 a (4 * b + 3) X (h_loc_732 _ hX₁) _ _ hBt
    rw [h_loc_15306] at h
    have hmono : #{y ∈ Icc (Fin.tail lo) (Fin.tail hi) | ∃ p : ℕ, p.Prime ∧ z < p ∧
        (p : ℤ) ^ 2 ∣ MvPolynomial.eval y c} ≤
          integer_pair_poly_bound c (recursive_elimination_bound n e transform_lift_condition_1 a (4 * b + 3)) (Fin.tail lo) (Fin.tail hi) := by
      unfold integer_pair_poly_bound
      apply card_le_card
      intro y
      simp only [mem_filter]
      rintro ⟨hy, p, hp, h_lt_49, hd⟩
      exact ⟨hy, p, hp, by omega, hd⟩
    calc (#{x ∈ Icc lo hi | ∃ p : ℕ, p.Prime ∧ z < p ∧
          (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.tail x) c} : ℝ)
        ≤ ((#(Icc (lo 0) (hi 0)) * #{y ∈ Icc (Fin.tail lo) (Fin.tail hi) | ∃ p : ℕ, p.Prime ∧
            z < p ∧ (p : ℤ) ^ 2 ∣ MvPolynomial.eval y c} : ℕ) : ℝ) :=
          Nat.cast_le.2 (card_filter_tail_le lo hi (fun y => ∃ p : ℕ, p.Prime ∧ z < p ∧
            (p : ℤ) ^ (2 : ℕ) ∣ MvPolynomial.eval y c))
      _ ≤ #(Icc (lo 0) (hi 0)) * (#(Icc (Fin.tail lo) (Fin.tail hi)) / (4 * ((b : ℝ) + 1))) := by
          push_cast
          gcongr
          exact (Nat.cast_le.2 hmono).trans h
      _ = #(Icc lo hi) / (4 * ((b : ℝ) + 1)) := by rw [hBc]; ring
  have hE : ∀ E : ℕ, 4 * (b + 1) * E ≤ z →
      (E : ℝ) / z * #(Icc lo hi) ≤ #(Icc lo hi) / (4 * ((b : ℝ) + 1)) := by
    intro E h_loc_2030
    have hle_121 : (4 * ((b : ℝ) + 1)) * E ≤ z := by exact_mod_cast h_loc_2030
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hzpos (by positivity)]
    nlinarith
  have hS₂ := h_arg_11120 (n + 1) 2 ![MvPolynomial.rename Fin.succ c, F₁] e transform_lift_condition_1 hcF
    (Fin.forall_fin_two.2 ⟨uniform_basis_bound_rename (Fin.succ_injective n) aev_102, hsF⟩) a z coordinate_height_bound_one X
    (h_loc_732 _ hX₂) lo hi hB
  have h_loc_18089 := h_arg_11120 (n + 1) 2 ![MvPolynomial.rename Fin.succ
      ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D), F₁] (exponent_degree_bound e)
    (coefficient_height_bound_2 n e transform_lift_condition_1) hDF
    (Fin.forall_fin_two.2 ⟨uniform_basis_bound_rename (Fin.succ_injective n) h_loc_15195,
      hsF.uniform_basis_bound_mono (by unfold exponent_degree_bound exponent_bound; omega) (le_number_field_bound e transform_lift_condition_1)⟩)
    a z coordinate_height_bound_one X (h_loc_732 _ hX₃) lo hi hB
  have h_loc_11752 := hE _ hz₂
  have h_loc_13482 := hE _ h_loc_12964
  have h_loc_17868 : ∀ y ∈ Icc (Fin.tail lo) (Fin.tail hi), (#{t ∈ Icc (lo 0) (hi 0) | ∃ p : ℕ,
      p.Prime ∧ z < p ∧ ¬ (p : ℤ) ∣ MvPolynomial.eval y D *
        MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℤ) F₁} : ℝ) ≤
        #(Icc (lo 0) (hi 0)) / (4 * ((b : ℝ) + 1)) := by
    intro y hy
    rw [mem_Icc] at hy
    have h_loc_20036 : ∀ i, |(y i : ℝ)| ≤ X := by
      intro i
      obtain ⟨h1, h2, -⟩ := hB i.succ
      have h3 : (lo i.succ : ℝ) ≤ y i := by exact_mod_cast hy.1 i
      have h4 : (y i : ℝ) ≤ hi i.succ := by exact_mod_cast hy.2 i
      rw [abs_le]
      constructor <;> linarith
    by_cases h0 : MvPolynomial.eval y D *
        MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff = 0
    · have hempty : ({t ∈ Icc (lo 0) (hi 0) | ∃ p : ℕ, p.Prime ∧
          z < p ∧ ¬ (p : ℤ) ∣ MvPolynomial.eval y D *
            MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
          (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℤ) F₁}) = ∅ := by
        apply filter_false_of_mem
        rintro t - ⟨p, -, -, hnd, -⟩
        exact hnd (h0 ▸ dvd_zero _)
      rw [hempty, card_empty, Nat.cast_zero]
      positivity
    have hlc : MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ≠ 0 :=
      right_ne_zero_of_mul h0
    have h_loc_22738 : ((MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y)).leadingCoeff =
        MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff :=
      leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc
    have eq_zero_of_rat_mul_integral : (MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y) ≠ 0 := by
      intro h
      rw [h, leadingCoeff_zero] at h_loc_22738
      exact hlc h_loc_22738.symm
    have exists_weighted_homogeneous_monic_relation : ((MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y)).natDegree ≤ e :=
      natDegree_map_le.trans (by
        rw [MvPolynomial.natDegree_finSuccEquiv]
        exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans hsF.1)
    have hcoeff : ∀ i, |(((MvPolynomial.finSuccEquiv ℤ n F₁).map
        (MvPolynomial.eval y)).coeff i : ℝ)| ≤ (X + 1) ^ (e + 1) := by
      intro i
      rw [Polynomial.coeff_map]
      calc _ ≤ ((e : ℝ) + 1) ^ n * transform_lift_condition_1 * X ^ e :=
            abs_eval_mv_polynomial_le _ (uniform_basis_bound_coeff hsF i) y (by linarith) h_loc_20036
        _ ≤ X * X ^ e := by gcongr
        _ = X ^ (e + 1) := by ring
        _ ≤ (X + 1) ^ (e + 1) := by gcongr; linarith
    have local_valuation_transfer_of_variable_family : U.map (MvPolynomial.eval y) *
        (MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y) +
        V.map (MvPolynomial.eval y) *
          derivative ((MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y)) =
        Polynomial.C (MvPolynomial.eval y D) := by
      rw [derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hUV,
        Polynomial.map_C]
    have exi_115 : ∀ t : ℤ, ((MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y)).eval t =
        MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℤ) F₁ :=
      fun t => (MvPolynomial.eval_eq_eval_mv_eval' y t F₁).symm
    obtain ⟨ha0, analytic_polynomial_condition_of_special_linear, hw0⟩ := hB 0
    have hlt_103 : (0 : ℝ) ≤ 1 / ((a : ℝ) + 1) := by positivity
    have h_le_3447 : 1 / ((a : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
    have h_le_720 : (0 : ℝ) ≤ X ^ (1 / ((a : ℝ) + 1)) := Real.rpow_nonneg (by linarith) _
    have hab : lo 0 ≤ hi 0 := by
      have : (0 : ℝ) ≤ ((hi 0 - lo 0 : ℤ) : ℝ) := h_le_720.trans hw0
      have : (0 : ℤ) ≤ hi 0 - lo 0 := by exact_mod_cast this
      omega
    obtain ⟨period_action_compatible, h_arg_11003⟩ : ∃ period_action_compatible : ℕ, #(Icc (lo 0) (hi 0)) = period_action_compatible := ⟨_, rfl⟩
    have hH : (period_action_compatible : ℤ) = hi 0 - lo 0 + 1 := by
      rw [← h_arg_11003, Int.card_Icc_of_le _ _ (by omega)]
      ring
    have h_loc_2273 : (period_action_compatible : ℝ) = (hi 0 : ℝ) - lo 0 + 1 := by
      have := congrArg (fun w : ℤ => (w : ℝ)) hH
      push_cast at this
      exact this
    have h_loc_14752 : Icc (lo 0) (hi 0) = Ioc (lo 0 - 1) (lo 0 - 1 + period_action_compatible) := by
      ext t
      simp only [mem_Icc, mem_Ioc]
      omega
    have ten_101 : (X + 1) ^ (1 / ((a : ℝ) + 1)) ≤ (period_action_compatible : ℝ) := by
      calc (X + 1) ^ (1 / ((a : ℝ) + 1)) ≤ X ^ (1 / ((a : ℝ) + 1)) + 1 :=
            add_one_rpow_le (by linarith) hlt_103 h_le_3447
        _ ≤ ((hi 0 - lo 0 : ℤ) : ℝ) + 1 := by linarith
        _ = period_action_compatible := by rw [h_loc_2273]; push_cast; ring
    have key := h_loc_6431 e (e + 1) a (4 * b + 3) z h_arg_7013 (X + 1)
      (by have := h_loc_732 _ h_loc_7540; linarith)
      ((MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y))
      (U.map (MvPolynomial.eval y)) (V.map (MvPolynomial.eval y)) (MvPolynomial.eval y D)
      (lo 0 - 1) period_action_compatible eq_zero_of_rat_mul_integral exists_weighted_homogeneous_monic_relation hcoeff local_valuation_transfer_of_variable_family (by push_cast; linarith)
      (by rw [h_loc_2273]; push_cast; linarith) ten_101
    rw [h_loc_15306] at key
    rw [h_arg_11003]
    refine le_trans ?_ key
    exact_mod_cast card_le_card (by
      rw [h_loc_14752]
      intro t
      simp only [mem_filter]
      rintro ⟨ht, p, hp, h_lt_49, hnd, hd⟩
      refine ⟨ht, p, hp, h_lt_49, by rwa [h_loc_22738], ?_⟩
      rwa [exi_115])
  have h_exists_121 : (#{x ∈ Icc lo hi | ∃ p : ℕ, p.Prime ∧ z < p ∧ ¬ (p : ℤ) ∣
      MvPolynomial.eval (Fin.tail x) D *
        MvPolynomial.eval (Fin.tail x) (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.cons (x 0) (Fin.tail x) : Fin (n + 1) → ℤ) F₁} : ℝ) ≤
        #(Icc lo hi) / (4 * ((b : ℝ) + 1)) := by
    calc _ ≤ ((∑ y ∈ Icc (Fin.tail lo) (Fin.tail hi), #{t ∈ Icc (lo 0) (hi 0) | ∃ p : ℕ,
            p.Prime ∧ z < p ∧ ¬ (p : ℤ) ∣ MvPolynomial.eval y D *
              MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
            (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℤ) F₁} : ℕ) : ℝ) := by
          refine Nat.cast_le.2 (card_filter_box_le_sum_fibers lo hi (fun t y => ∃ p : ℕ, p.Prime ∧
            z < p ∧ ¬ (p : ℤ) ∣ MvPolynomial.eval y D *
              MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
            (p : ℤ) ^ (2 : ℕ) ∣ MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℤ) F₁))
      _ ≤ ∑ y ∈ Icc (Fin.tail lo) (Fin.tail hi),
            (#(Icc (lo 0) (hi 0)) : ℝ) / (4 * ((b : ℝ) + 1)) := by
          push_cast
          exact sum_le_sum h_loc_17868
      _ = #(Icc lo hi) / (4 * ((b : ℝ) + 1)) := by
          rw [sum_const, nsmul_eq_mul, hBc]
          ring
  have hsplit := card_filter_le_sum_four (Icc lo hi)
    (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval x (MvPolynomial.rename Fin.succ c * F₁))
    (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.tail x) c)
    (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧
      ∀ i, (p : ℤ) ∣ MvPolynomial.eval x (![MvPolynomial.rename Fin.succ c, F₁] i))
    (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧ ∀ i, (p : ℤ) ∣ MvPolynomial.eval x
      (![MvPolynomial.rename Fin.succ
        ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D), F₁] i))
    (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧ ¬ (p : ℤ) ∣
      MvPolynomial.eval (Fin.tail x) D *
        MvPolynomial.eval (Fin.tail x) (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.cons (x 0) (Fin.tail x) : Fin (n + 1) → ℤ) F₁)
    (by
      rintro x - ⟨p, hp, h_lt_49, hdvd⟩
      have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hrc : MvPolynomial.eval x (MvPolynomial.rename Fin.succ c) =
          MvPolynomial.eval (Fin.tail x) c := by
        rw [MvPolynomial.eval_rename]
        rfl
      have h_loc_7313 : MvPolynomial.eval x (MvPolynomial.rename Fin.succ
          ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D)) =
          MvPolynomial.eval (Fin.tail x) D *
            MvPolynomial.eval (Fin.tail x) (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff := by
        rw [MvPolynomial.eval_rename, map_mul, mul_comm]
        rfl
      rw [map_mul, hrc] at hdvd
      by_cases hpc : (p : ℤ) ∣ MvPolynomial.eval (Fin.tail x) c
      · by_cases h_loc_17082 : (p : ℤ) ∣ MvPolynomial.eval x F₁
        · refine Or.inl (Or.inl (Or.inr ⟨p, hp, h_lt_49, ?_⟩))
          intro i
          fin_cases i
          · simpa [hrc] using hpc
          · simpa using h_loc_17082
        · exact Or.inl (Or.inl (Or.inl ⟨p, hp, h_lt_49, hp'.pow_dvd_of_dvd_mul_right 2 h_loc_17082 hdvd⟩))
      · have hp2 : (p : ℤ) ^ 2 ∣ MvPolynomial.eval x F₁ := hp'.pow_dvd_of_dvd_mul_left 2 hpc hdvd
        by_cases h_loc_2611 : (p : ℤ) ∣ MvPolynomial.eval (Fin.tail x) D *
            MvPolynomial.eval (Fin.tail x) (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff
        · refine Or.inl (Or.inr ⟨p, hp, h_lt_49, ?_⟩)
          intro i
          fin_cases i
          · change (p : ℤ) ∣ MvPolynomial.eval x (MvPolynomial.rename Fin.succ
              ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D))
            rw [h_loc_7313]
            exact h_loc_2611
          · simpa using (dvd_pow_self (p : ℤ) two_ne_zero).trans hp2
        · refine Or.inr ⟨p, hp, h_lt_49, h_loc_2611, ?_⟩
          rwa [Fin.cons_self_tail])
  unfold integer_specialization_size at hS₂ h_loc_18089
  have h_loc_8867 := (Nat.cast_le (α := ℝ)).2 hsplit
  push_cast at h_loc_8867
  have hq : (#(Icc lo hi) : ℝ) / (4 * ((b : ℝ) + 1)) = #(Icc lo hi) / ((b : ℝ) + 1) / 4 := by
    rw [div_div, mul_comm]
  linarith

end Corollaries_1.power_nonresonance
