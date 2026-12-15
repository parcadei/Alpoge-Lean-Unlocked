import P.ExistsIndependentMinor_M40325

open ExplicitBounds_1.ArithmeticBounds
namespace WronskianLattices

open Matrix

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {P : Matrix κ κ ℝ} {b ρ t : ℕ}

omit [DecidableEq κ] in
private theorem positive_definite_value_nonneg (h : P.PosDef) (x : κ → ℝ) : 0 ≤ value_1 P x := by
  simpa [value_1] using h.posSemidef.dotProduct_mulVec_nonneg x

omit [DecidableEq κ] in
private theorem cast_mul_vec_zmod (g : Matrix κ κ ℤ) (z : κ → ℤ) :
    ((↑) ∘ (g *ᵥ z) : κ → ℝ) = g.map (↑) *ᵥ ((↑) ∘ z) :=
      funext fun i => by simp [mulVec, dotProduct]

private theorem nat_abs_matrix_prod_entry_le (ht : Fintype.card κ ≤ t) (l : List (Matrix κ κ ℤ))
    (h : ∀ x ∈ l, ∀ i j, (x i j).natAbs ≤ b) (i j : κ) :
      (l.prod i j).natAbs ≤ (t * b + 1) ^ l.length := by
  induction l generalizing i j with
  | nil => rw [List.prod_nil, one_apply]; split_ifs <;> simp
  | cons x l ih =>
    rw [List.prod_cons, mul_apply, List.length_cons, pow_succ']
    refine (Int.natAbs_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (b * (t * b + 1) ^ l.length) fun k _ => ?_).trans ?_)
    · rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (h x (.head _) i k) (ih (fun y m => h y (.tail _ m)) k j)
    · rw [smul_eq_mul, ← mul_assoc]
      exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ ht).trans (Nat.le_succ _))

omit [DecidableEq κ] in
private theorem quadratic_value_mul_vec_le (ht : Fintype.card κ ≤ t) (h : P.PosDef) {g : Matrix κ κ ℤ}
    (hg : ∀ i, value_1 P ((↑) ∘ gᵀ i) ≤ ρ) {z : κ → ℤ} (hz : ∀ i, (z i).natAbs ≤ b) :
    value_1 P ((↑) ∘ (g *ᵥ z)) ≤ (t * t * (b * b * ρ) : ℕ) := by
  have two (x y : κ → ℝ) (p : value_1 P x ≤ ρ) (q : value_1 P y ≤ ρ) : |x ⬝ᵥ P *ᵥ y| ≤ ρ := by
    have s : y ⬝ᵥ P *ᵥ x = x ⬝ᵥ P *ᵥ y := by
      rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, show Pᵀ = P from h.1]
    have u := positive_definite_value_nonneg h (x + y)
    have v := positive_definite_value_nonneg h (x - y)
    simp only [value_1, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
      dotProduct_sub, s] at *
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have e : ((↑) ∘ (g *ᵥ z) : κ → ℝ) = ∑ i, (z i : ℝ) • ((↑) ∘ gᵀ i) :=
    funext fun i => by simp [mulVec, dotProduct, mul_comm]
  have c (i) : |(z i : ℝ)| ≤ b := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast hz i
  rw [e, value_1, mulVec_sum, sum_dotProduct]
  refine (Finset.sum_le_card_nsmul _ _ (t * (b * b * ρ) : ℝ) fun i _ => ?_).trans ?_
  · rw [dotProduct_sum]
    refine (Finset.sum_le_card_nsmul _ _ (b * b * ρ : ℝ) fun j _ =>
      (le_abs_self _).trans ?_).trans ?_
    · rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul,
        mul_assoc]
      gcongr
      exacts [c i, c j, two _ _ (hg i) (hg j)]
    · rw [nsmul_eq_mul, Finset.card_univ]
      gcongr
  · rw [nsmul_eq_mul, Finset.card_univ]
    push_cast
    rw [mul_assoc (t : ℝ)]
    gcongr

end

theorem matrix_size_bound_computable : Computable matrix_size_bound_of_quadratic_index_term := by
  have c : Computable add_two_pow_twice := by unfold add_two_pow_twice; fun_prop
  have S : Computable₂ matrix_size_bound_2 := by unfold Computable₂ matrix_size_bound_2; fun_prop
  have b : Computable matrix_square_times_sum_bound :=
    IntegerArithmetic_1.computable_mul_3 (IntegerArithmetic_1.computable_mul_3 .id .id)
    (IntegerArithmetic_1.computable_pointwise_add_2 .id c)
  have e : Computable matrix_entry_bound :=
    S.comp .id (IntegerArithmetic_1.computable_mul_3 (IntegerArithmetic_1.computable_pointwise_add_2
      (IntegerArithmetic_1.computable_pointwise_add_2 (.const 1) (IntegerArithmetic_1.computable_pointwise_pow .id
      (.const 2))) (IntegerArithmetic_1.computable_pointwise_add_2 (.const 2)
      (S.comp .id (IntegerArithmetic_1.computable_mul_3 (IntegerArithmetic_1.computable_mul_3
        (.const 2) .id) (IntegerArithmetic_1.computable_pointwise_add_2 .id c))))) b)
  have p : Computable matrix_index_bound_1 :=
    IntegerArithmetic_1.computable_pointwise_pow (IntegerArithmetic_1.computable_pointwise_add_2
    (IntegerArithmetic_1.computable_mul_3 .id e) (.const 1))
    (IntegerArithmetic_1.computable_pointwise_pow (IntegerArithmetic_1.computable_pointwise_add_2
      (IntegerArithmetic_1.computable_mul_3 (.const 2) e) (.const 1))
      (IntegerArithmetic_1.computable_mul_3 .id (IntegerArithmetic_1.computable_mul_3 .id .id)))
  exact S.comp .id (IntegerArithmetic_1.computable_pointwise_add_2 b (IntegerArithmetic_1.computable_mul_3
    (IntegerArithmetic_1.computable_mul_3 .id .id) (IntegerArithmetic_1.computable_mul_3
    (IntegerArithmetic_1.computable_mul_3 p p) b)))

variable {κ σ : Type} [Fintype κ] [DecidableEq κ] [Fintype σ] {A : σ → Matrix κ κ ℤ} {adj : σ →
    σ} {t : ℕ}
  {P Q : Matrix κ κ ℝ}

attribute [local irreducible] matrix_size_bound_2 matrix_square_times_sum_bound matrix_entry_bound matrix_index_bound_1 add_two_pow_twice

private theorem exists_factorization_of_labels (hκ : Fintype.card κ ≤ t) (hσ : Fintype.card σ ≤ t) (b : ℕ) :
    ∃ C : Finset (σ → Matrix κ κ ℤ), C.card ≤ (2 * b + 1) ^ (t * (t * t)) ∧
      ∀ x : σ → Matrix κ κ ℤ, (∀ a i j, (x a i j).natAbs ≤ b) → x ∈ C := by
  classical
  let C : Finset (σ → κ → κ → ℤ) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => Fintype.piFinset fun _ =>
      Finset.Icc (-b : ℤ) b
  have c : C.card ≤ (2 * b + 1) ^ (t * (t * t)) := by
    simp only [C, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc,
      ← pow_mul]
    rw [show ((b : ℤ) + 1 - -b).toNat = 2 * b + 1 by omega]
    exact Nat.pow_le_pow_right (by
      omega) ((Nat.mul_le_mul (Nat.mul_le_mul hκ hκ) hσ).trans_eq (mul_assoc _ _ _))
  have m (x : σ → κ → κ → ℤ) (h : ∀ a i j, (x a i j).natAbs ≤ b) : x ∈ C := by
    simpa only [C, Fintype.mem_piFinset, Finset.mem_Icc, ← abs_le, Int.abs_eq_natAbs,
      Nat.cast_le] using h
  exact ⟨C, c, m⟩

private theorem exists_commuting_unimodular_pair (hκ : Fintype.card κ ≤ t) (hσ : Fintype.card σ ≤ t)
    (hP : BoundedAdjointLattice A adj t P)
    (hQ : BoundedAdjointLattice A adj t Q) (p : WronskianValuationBounds t P) (q : WronskianValuationBounds t Q) :
      ∃ u g : Matrix κ κ ℤ, IsUnit u ∧ IsUnit g ∧
      (∀ a, u * A a = A a * u) ∧ (∀ i, value_1 P ((↑) ∘ gᵀ i) ≤ matrix_square_times_sum_bound t) ∧
        ∀ i, value_1 Q ((↑) ∘ (u * g)ᵀ i) ≤ (t * t * (matrix_index_bound_1 t * matrix_index_bound_1 t * matrix_square_times_sum_bound t) :
          ℕ) := by
  classical
  have up {F : Matrix κ κ ℝ} (h : WronskianValuationBounds t F) : WronskianValuationBounds (t + add_two_pow_twice t) F :=
    h.imp fun _ k => ⟨k.1, fun i => (k.2 i).trans (Nat.cast_le.2 (Nat.le_add_right _ _))⟩
  obtain ⟨n, F, rfl, rfl, adm, step⟩ := exists_bounded_matrix_chain hκ (Nat.le_add_left _ t) hP hQ (up p) (up q)
  choose! g₀ unit short using fun i (h : i ≤ n) =>
    exists_bounded_unimodular_basis hκ (adm i h).1.posDef (adm i h).2
  rw [← matrix_square_times_sum_bound] at short
  obtain ⟨g, hg⟩ : ∃ g : ℕ → (Matrix κ κ ℤ)ˣ, ∀ i ≤ n, (g i : Matrix κ κ ℤ) = g₀ i :=
    ⟨fun i => if h : i ≤ n then (unit i h).unit else 1, fun i h => by simp [h]⟩
  have small (i) (h : i ≤ n) {x : Matrix κ κ ℤ} {c : ℕ}
      (hc : c ≤ t ^ 2 + (2 + matrix_size_bound_2 t (2 * t * (t + add_two_pow_twice t))))
      (k : ∀ j, value_1 (F i) ((↑) ∘ xᵀ j) ≤ c * matrix_square_times_sum_bound t) (j l) :
        ((((g i)⁻¹).1 * x) j l).natAbs ≤ matrix_entry_bound t := by
    rw [matrix_entry_bound]
    refine short_vector_coordinate_bound hκ (adm i h).1.posDef (adm i h).1.separated (g := g₀ i)
      (z := (((g i)⁻¹).1 * x)ᵀ l)
      ((isUnit_iff_isUnit_det _).1 (unit i h)).ne_zero (fun j => (short i h j).trans ?_) ?_ j
    · exact_mod_cast Nat.le_mul_of_pos_left _ (by omega)
    · rw [← hg i h, show (g i).1 *ᵥ (((g i)⁻¹).1 * x)ᵀ l = xᵀ l from
        congrFun (congrArg transpose (Units.mul_inv_cancel_left (g i) x)) l]
      exact (k l).trans (by exact_mod_cast Nat.mul_le_mul_right _ (by omega))
  obtain ⟨C, card, finite_permutation_filtration_bound⟩ := exists_factorization_of_labels hκ hσ (matrix_entry_bound t)
  refine Exists.elim (exists_colored_coset_chain
    ((Submonoid.centralizer (Set.range A)).units) {x | ∀ i j, ((x⁻¹).1 i j).natAbs ≤ matrix_entry_bound t}
    (fun x a => (x⁻¹).1 * (A a * x)) (fun x y h => ?_) (fun u hu x => ?_) C n g (fun i h =>
      ?_) fun i h => ?_)
    fun u ⟨hu, l, len, mem, e⟩ => ?_
  · refine Submonoid.mem_units_of_val_mem_inv_val_mem _ ?_ ?_ <;> rintro _ ⟨a, rfl⟩
    · have := congrFun h a
      simp only [Units.val_mul]
      rw [← mul_assoc, ← Units.mul_inv_cancel_left y (A a * y), ← this]
      simp only [mul_assoc, Units.mul_inv, mul_one]
    · have := congrFun h a
      simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul]
      rw [← mul_assoc, ← Units.mul_inv_cancel_left x (A a * x), this]
      simp only [mul_assoc, Units.mul_inv, mul_one]
  · refine funext fun a => ?_
    simp only [_root_.mul_inv_rev, Units.val_mul]
    rw [← mul_assoc (A a), show A a * u = u * A a from hu.1 _ ⟨a, rfl⟩, mul_assoc, mul_assoc,
      Units.inv_mul_cancel_left]
  · refine finite_permutation_filtration_bound _ fun a => small i h (Nat.le_add_right _ _) fun j => ?_
    rw [hg i h, show (A a * g₀ i)ᵀ j = A a *ᵥ (g₀ i)ᵀ j from rfl, cast_mul_vec_zmod]
    exact ((adm i h).1.bounded a _).trans (by push_cast; gcongr; exact short i h j)
  · simp only [Set.mem_ofPred_eq, _root_.mul_inv_rev, inv_inv, Units.val_mul]
    refine small (i + 1) h (Nat.le_add_left _ _) fun j => (step i h _).trans ?_
    rw [hg i h.le]
    push_cast
    gcongr
    exact short i h.le j
  · have e' : u.1 * g₀ 0 = g₀ n * (l.reverse.map fun x => (x⁻¹).1).prod := by
      rw [← hg n le_rfl, ← hg 0 n.zero_le, e, show (l.reverse.map fun x =>
        (x⁻¹).1).prod = (l.prod⁻¹).1 by
        rw [List.prod_inv_reverse, ← Units.coeHom_apply, map_list_prod, List.map_reverse,
          List.map_reverse, List.map_map]
        rfl, ← Units.val_mul (u * g 0 * l.prod), mul_inv_cancel_right, Units.val_mul]
    refine ⟨u, g₀ 0, u.isUnit, unit 0 n.zero_le, fun a => (hu.1 _ ⟨a, rfl⟩).symm, short 0 n.zero_le,
      fun i => ?_⟩
    rw [e']
    generalize hw : (l.reverse.map fun x => (x⁻¹).1).prod = w
    rw [show (g₀ n * w)ᵀ i = g₀ n *ᵥ wᵀ i from rfl]
    refine quadratic_value_mul_vec_le hκ hQ.posDef (short n le_rfl) fun j => ?_
    rw [transpose_apply, ← hw, matrix_index_bound_1]
    refine (nat_abs_matrix_prod_entry_le hκ _ (List.forall_mem_map.2 fun x m =>
      mem x (List.mem_reverse.1 m)) j i).trans ?_
    rw [List.length_map, List.length_reverse]
    exact Nat.pow_le_pow_right (by omega) (len.trans card)

theorem exists_commuting_lattice_unit (hκ : Fintype.card κ ≤ t) (hσ : Fintype.card σ ≤ t) (hP : BoundedAdjointLattice A adj t P)
    (hQ : BoundedAdjointLattice A adj t Q) (p : WronskianValuationBounds t P) (q : WronskianValuationBounds t Q) : ∃ u : Matrix κ κ ℤ, IsUnit u ∧
      (∀ a, u * A a = A a * u) ∧ ∀ x, value_1 Q (u.map (↑) *ᵥ x) ≤ matrix_size_bound_of_quadratic_index_term t * value_1 P x := by
  obtain ⟨u, g, hu, hg, comm, h₁, h₂⟩ := exists_commuting_unimodular_pair hκ hσ hP hQ p q
  have pos : ((u.map ((↑) : ℤ → ℝ))ᵀ * Q * u.map ((↑) : ℤ → ℝ)).PosDef :=
    hQ.posDef.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit
      (hu.map (Int.castRingHom ℝ).mapMatrix))
  have val (x) :
    value_1 ((u.map ((↑) : ℤ → ℝ))ᵀ * Q * u.map ((↑) : ℤ → ℝ)) x = value_1 Q (u.map (↑) *ᵥ x) := by
    simp only [value_1, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  refine ⟨u, hu, comm, fun x =>
    (val x).ge.trans (matrix_bound_of_det_ne_zero hκ pos hP.posDef hP.separated (x := gᵀ)
    (det_transpose g ▸ ((isUnit_iff_isUnit_det _).1 hg).ne_zero) (fun i => ?_)
    (fun i => (h₁ i).trans (Nat.cast_le.2 (Nat.le_add_right _ _))) x)⟩
  rw [val, ← cast_mul_vec_zmod]
  exact (h₂ i).trans (Nat.cast_le.2 (Nat.le_add_left _ _))

end WronskianLattices
