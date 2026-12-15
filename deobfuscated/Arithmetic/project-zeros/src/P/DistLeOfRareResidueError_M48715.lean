module
public import P.ExistsBoundedLocalIdealExpansion_M50631

@[expose] public section

namespace Ari_102.PolynomialEliminationData.ResidueCoordinates
open Finset Classical
open Fintype (card)
noncomputable section

def dist_le_of_rare_residue_error (i k : ℕ) : determinant_product_equations →+ (Fin i → ZMod k) where
  toFun e j := (e j : ℤ)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

def box (i d : ℕ) : Set determinant_product_equations := {e | (∀ j ∈ e.support, j < i) ∧ sum_nat_abs_coeff_le e ≤ d}

lemma abs_coeff_le_sum_abs_coeff (e : determinant_product_equations) (j : ℕ) : (e j).natAbs ≤ sum_nat_abs_coeff_le e := by
  unfold sum_nat_abs_coeff_le
  by_cases h : j ∈ e.support
  · exact Finset.single_le_sum (f := fun k => (e k).natAbs) (fun _ _ => Nat.zero_le _) h
  · simp [Finsupp.notMem_support_iff.mp h]

lemma box_encoding_inj_on (i d : ℕ) : Set.InjOn (dist_le_of_rare_residue_error i (2 * d + 1)) (box i d) := by
  intro e he e' lie_bracket_eq_zero_of_ne h
  ext j
  by_cases hj : j < i
  · have h1 := congrFun h ⟨j, hj⟩
    simp only [dist_le_of_rare_residue_error, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h1
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
    have a1 : |e j| ≤ d := by rw [Int.abs_eq_natAbs]; exact_mod_cast (abs_coeff_le_sum_abs_coeff e j).trans he.2
    have a2 : |e' j| ≤ d := by rw [Int.abs_eq_natAbs]; exact_mod_cast (abs_coeff_le_sum_abs_coeff e' j).trans lie_bracket_eq_zero_of_ne.2
    have := Int.eq_zero_of_abs_lt_dvd h1 (by
      rw [abs_lt]; push_cast; constructor <;> linarith [abs_le.mp a1, abs_le.mp a2])
    linarith
  · have h0 : ∀ f ∈ box i d, f j = 0 := fun f hf => by
      by_contra eva_108; exact hj (hf.1 j (Finsupp.mem_support_iff.mpr eva_108))
    rw [h0 e he, h0 e' lie_bracket_eq_zero_of_ne]

lemma differential_weight_eq_map_domain (i d : ℕ) (P : determinant_product_equations → Prop) :
    ∃ φ : AddMonoidAlgebra ℤ (Fin i → ZMod (2 * d + 1)) →+ ℚ, ∀ w : DifferentialHeightData, (∀ e ∈ w.coeff.support, e ∈ box i d) →
      differential_equation_weight P w = φ (AddMonoidAlgebra.mapDomainRingHom ℤ (dist_le_of_rare_residue_error i (2 * d + 1)) w) := by
  classical
  set s := Function.invFunOn (dist_le_of_rare_residue_error i (2 * d + 1)) (box i d)
  have hinv : ∀ e ∈ box i d, s (dist_le_of_rare_residue_error i (2 * d + 1) e) = e := fun e he => (box_encoding_inj_on i d).leftInvOn_invFunOn he
  refine ⟨{ toFun := fun v => differential_equation_weight P (AddMonoidAlgebra.mapDomain s v), map_zero' := ?_, map_add' := ?_ }, ?_⟩
  · simp [differential_equation_weight]
  · intro v v'
    simp only [AddMonoidAlgebra.mapDomain_add, differential_equation_weight, AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (by simp) (by intros; split_ifs <;> push_cast <;> ring)
  · intro w hw
    show differential_equation_weight P w = differential_equation_weight P (AddMonoidAlgebra.mapDomain s (AddMonoidAlgebra.mapDomain (dist_le_of_rare_residue_error i (2 * d + 1)) w))
    congr 1
    simp only [AddMonoidAlgebra.mapDomain]
    rw [← Finsupp.mapDomain_comp, Finsupp.mapDomain_congr (f := s ∘ dist_le_of_rare_residue_error i (2 * d + 1)) (g := id)
      (fun e he => hinv e (hw e he)), Finsupp.mapDomain_id]

lemma additive_map_mul_eq_sum {G : Type} [Fintype G] [AddMonoid G] (φ : AddMonoidAlgebra ℤ G →+ ℚ)
    (a b : AddMonoidAlgebra ℤ G) : φ (a * b) = ∑ g, a.coeff g * φ (.single g 1 * b) := by
  conv_lhs => rw [← a.sum_coeff_single]
  rw [Finsupp.sum_fintype _ _ (fun _ => AddMonoidAlgebra.single_zero _), Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [show (AddMonoidAlgebra.single g (a.coeff g) : AddMonoidAlgebra ℤ G) = a.coeff g • .single g 1 by
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one], smul_mul_assoc, map_zsmul, zsmul_eq_mul]

theorem rank_factorized_matrix_le {X Y M : Type} [Fintype X] [Fintype Y] [Fintype M] {i d : ℕ} (P : determinant_product_equations → Prop) (T : X → Y → DifferentialHeightData)
    (A : M → X → DifferentialHeightData) (B : M → Y → DifferentialHeightData) (hT : ∀ x y, T x y = ∑ m, A m x * B m y)
    (height_bound_scaled_monomial : ∀ x y, ∀ e ∈ (T x y).coeff.support, e ∈ box i d) :
    (Matrix.of fun x y => differential_equation_weight P (T x y)).rank ≤ (2 * d + 1) ^ i * card M := by
  obtain ⟨φ, hφ⟩ := differential_weight_eq_map_domain i d P
  have h_loc_21243 : (Matrix.of fun x y => differential_equation_weight P (T x y)) =
      (Matrix.of fun x (exists_congruent_lift_of_small_coordinates : (Fin i → ZMod (2 * d + 1)) × M) =>
        (((AddMonoidAlgebra.mapDomainRingHom ℤ (dist_le_of_rare_residue_error i (2 * d + 1)) (A exists_congruent_lift_of_small_coordinates.2 x)).coeff exists_congruent_lift_of_small_coordinates.1 : ℤ) : ℚ)) *
      Matrix.of fun (exists_congruent_lift_of_small_coordinates : (Fin i → ZMod (2 * d + 1)) × M) y =>
        φ (.single exists_congruent_lift_of_small_coordinates.1 1 * AddMonoidAlgebra.mapDomainRingHom ℤ (dist_le_of_rare_residue_error i (2 * d + 1)) (B exists_congruent_lift_of_small_coordinates.2 y)) := by
    ext x y
    rw [Matrix.of_apply, hφ _ (height_bound_scaled_monomial x y), hT, map_sum, map_sum]
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun m _ => by rw [map_mul, additive_map_mul_eq_sum]
  rw [h_loc_21243]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans_eq ?_)
  simp [Fintype.card_prod, ZMod.card]

variable {X : Type} [Fintype X]

lemma linear_forms_determinant_bound (A : Matrix X X ℚ) (r : X → ℚ) (h : ∀ x y, |A x y| ≤ r x) :
    |A.det| ≤ (card X).factorial * ∏ x, r x := by
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => ∏ x, r x) fun σ _ => ?_).trans_eq ?_)
  · have hs : |((Equiv.Perm.sign σ : ℤ) : ℚ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [abs_mul, hs, one_mul, Finset.abs_prod, ← Equiv.prod_comp σ r]
    gcongr with i
    exact h _ _
  · simp [Fintype.card_perm, nsmul_eq_mul]

def exists_iterate_close_to_constant (S : Finset X) (A E : Matrix X X ℚ) : Matrix X X ℚ := Matrix.of fun x y => if x ∈ S then A x y else E x y

lemma card_le_rank_of_det_ne_zero (A E : Matrix X X ℚ) (S : Finset X) (h : (exists_iterate_close_to_constant S A E).det ≠ 0) :
    #S ≤ A.rank := by
  have hli := (Matrix.linearIndependent_rows_of_det_ne_zero h).comp ((↑) : S → X) Subtype.val_injective
  have height_bihomogeneous_le : ((fun i => exists_iterate_close_to_constant S A E i) ∘ ((↑) : S → X)) = fun x : S => A.row x := by
    funext x; ext y; simp [exists_iterate_close_to_constant, x.2, Matrix.row]
  rw [height_bihomogeneous_le] at hli
  rw [Matrix.rank_eq_finrank_span_row, ← Fintype.card_coe, ← finrank_span_eq_card hli]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))

lemma abs_det_perturbation_le (A E : Matrix X X ℚ) {a ε : ℚ} (hε : 0 < ε) (h_loc_15535 : ε ≤ a) (hA : ∀ x y, |A x y| ≤ a)
    (hE : ∀ x y, |E x y| ≤ ε) :
    |(A + E).det| ≤ 2 ^ card X * ((card X).factorial * (ε ^ card X * (a / ε) ^ A.rank)) := by
  have hsum : (A + E).det = ∑ S : Finset X, (exists_iterate_close_to_constant S A E).det := by
    have := (Matrix.detRowAlternating (R := ℚ) (n := X)).toMultilinearMap.map_add_univ A E
    simp only [AlternatingMap.coe_multilinearMap] at this
    refine this.trans (Finset.sum_congr rfl fun S _ => congrArg _ ?_)
    ext x y
    simp only [exists_iterate_close_to_constant, Matrix.of_apply, Finset.piecewise]
    split_ifs <;> rfl
  have h1 : 1 ≤ a / ε := by rw [le_div_iff₀ hε]; linarith
  have key : ∀ S : Finset X, |(exists_iterate_close_to_constant S A E).det| ≤ (card X).factorial * (ε ^ card X * (a / ε) ^ A.rank) := by
    intro S
    by_cases hd : (exists_iterate_close_to_constant S A E).det = 0
    · rw [hd, abs_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hε.le _) (pow_nonneg (by linarith) _))
    refine (linear_forms_determinant_bound _ (fun x => if x ∈ S then a else ε) fun x y => ?_).trans ?_
    · simp only [exists_iterate_close_to_constant, Matrix.of_apply]
      split_ifs
      exacts [hA x y, hE x y]
    · gcongr
      calc (∏ x, if x ∈ S then a else ε) = ∏ x, ε * (if x ∈ S then a / ε else 1) := by
            refine Finset.prod_congr rfl fun x _ => ?_
            split_ifs
            · field_simp
            · ring
        _ = ε ^ card X * (a / ε) ^ #S := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_ite_mem, Finset.univ_inter,
              Finset.prod_const]
        _ ≤ _ := by
            gcongr
            exact card_le_rank_of_det_ne_zero A E S hd
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun S _ => key S).trans_eq ?_)
  simp [Finset.card_univ, Fintype.card_finset, nsmul_eq_mul]

lemma one_le_abs_det_identity_sub_twice (Z : Matrix X X ℤ) : 1 ≤ |(1 - 2 • Z).det| := by
  refine Int.one_le_abs fun h => ?_
  have := congrArg (Int.castRingHom (ZMod 2)) h
  rw [RingHom.map_det, map_zero] at this
  have h2 : (Int.castRingHom (ZMod 2)).mapMatrix (1 - 2 • Z) = 1 := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, map_sub, eq_intCast,
      Matrix.one_apply]
    split_ifs <;> simp <;> left <;> decide
  rw [h2, Matrix.det_one] at this
  exact one_ne_zero this

lemma card_pow_le_rank_bound (A : Matrix X X ℚ) {h : ℕ} (hN : 0 < card X) (hA : ∀ x y, |A x y| ≤ 2 ^ h)
    (hc : ∀ x y, congruent_at_prime (1 / (16 * card X)) (algebraic_independent_of_adjoin_eq_top (x = y) / 2) (A x y)) :
    (4 : ℚ) ^ card X ≤ (2 ^ h * (16 * card X)) ^ A.rank := by
  simp only [congruent_at_prime] at hc
  choose z hz using hc
  have hE : ∀ x y, |(Matrix.of fun x y => algebraic_independent_of_adjoin_eq_top (x = y) / 2 - A x y - z x y : Matrix X X ℚ) x y| ≤ 1 / (16 * card X) :=
    fun x y => hz x y
  have h_loc_3018 : A + Matrix.of (fun x y => algebraic_independent_of_adjoin_eq_top (x = y) / 2 - A x y - z x y) =
      (1 / 2 : ℚ) • (Int.castRingHom ℚ).mapMatrix (1 - 2 • Matrix.of z) := by
    ext x y
    simp only [Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.sub_apply, Matrix.one_apply, algebraic_independent_of_adjoin_eq_top, smul_eq_mul, eq_intCast]
    split_ifs <;> simp only [nsmul_eq_mul] <;> push_cast <;> ring
  have dif_105 : (A + Matrix.of (fun x y => algebraic_independent_of_adjoin_eq_top (x = y) / 2 - A x y - z x y)).det =
      (1 / 2) ^ card X * (((1 - 2 • Matrix.of z).det : ℤ) : ℚ) := by
    rw [h_loc_3018, Matrix.det_smul, ← RingHom.map_det]
    rfl
  have hN' : (1 : ℚ) ≤ card X := by exact_mod_cast hN
  have hε : (0 : ℚ) < 1 / (16 * card X) := by positivity
  have h_loc_15535 : 1 / (16 * (card X : ℚ)) ≤ 2 ^ h :=
    calc 1 / (16 * (card X : ℚ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      _ ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have up := abs_det_perturbation_le A _ hε h_loc_15535 hA hE
  have low : (1 / 2 : ℚ) ^ card X ≤ |(A + Matrix.of (fun x y => algebraic_independent_of_adjoin_eq_top (x = y) / 2 - A x y - z x y)).det| := by
    rw [dif_105, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℚ) < 1 / 2)]
    have : (1 : ℚ) ≤ |(((1 - 2 • Matrix.of z).det : ℤ) : ℚ)| := by exact_mod_cast one_le_abs_det_identity_sub_twice (Matrix.of z)
    nlinarith [pow_pos (by norm_num : (0 : ℚ) < 1 / 2) (card X)]
  have hfac : (((card X).factorial : ℕ) : ℚ) ≤ (card X : ℚ) ^ card X := by exact_mod_cast Nat.factorial_le_pow _
  have height_ratio_le : (2 : ℚ) ^ h / (1 / (16 * card X)) = 2 ^ h * (16 * card X) := by field_simp
  rw [height_ratio_le] at up
  have h_loc_9582 : (2 : ℚ) * card X * (1 / (16 * card X)) = 1 / 8 := by field_simp; norm_num
  have : (1 / 2 : ℚ) ^ card X ≤ (1 / 8) ^ card X * (2 ^ h * (16 * card X)) ^ A.rank :=
    calc (1 / 2 : ℚ) ^ card X
        ≤ 2 ^ card X * ((card X).factorial * ((1 / (16 * card X)) ^ card X * (2 ^ h * (16 * card X)) ^ A.rank)) :=
          low.trans up
      _ ≤ 2 ^ card X * ((card X) ^ card X * ((1 / (16 * card X)) ^ card X * (2 ^ h * (16 * card X)) ^ A.rank)) := by
          gcongr
      _ = _ := by
          rw [← h_loc_9582, mul_pow (2 * (card X : ℚ)) (1 / (16 * card X)), mul_pow (2 : ℚ) (card X : ℚ)]
          ring
  calc (4 : ℚ) ^ card X = 8 ^ card X * (1 / 2) ^ card X := by rw [← mul_pow]; norm_num
    _ ≤ 8 ^ card X * ((1 / 8) ^ card X * (2 ^ h * (16 * card X)) ^ A.rank) := by gcongr
    _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num

theorem card_le_rank_mul_log (A : Matrix X X ℚ) {h : ℕ} (hA : ∀ x y, |A x y| ≤ 2 ^ h)
    (hc : ∀ x y, congruent_at_prime (1 / (16 * card X)) (algebraic_independent_of_adjoin_eq_top (x = y) / 2) (A x y)) :
    card X ≤ A.rank * (h + Nat.log 2 (card X) + 8) := by
  rcases Nat.eq_zero_or_pos (card X) with hN | hN
  · rw [hN]
    exact Nat.zero_le _
  have h4 := card_pow_le_rank_bound A hN hA hc
  have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (card X)
  have key : (4 : ℕ) ^ card X ≤ (2 ^ (h + Nat.log 2 (card X) + 5)) ^ A.rank := by
    have : ((4 : ℕ) ^ card X : ℚ) ≤ ((2 ^ (h + Nat.log 2 (card X) + 5) : ℕ) : ℚ) ^ A.rank := by
      push_cast
      refine h4.trans (pow_le_pow_left₀ (by positivity) ?_ _)
      have : (card X : ℚ) ≤ 2 ^ (Nat.log 2 (card X) + 1) := by exact_mod_cast hlt.le
      calc (2 : ℚ) ^ h * (16 * card X) ≤ 2 ^ h * (16 * 2 ^ (Nat.log 2 (card X) + 1)) := by gcongr
        _ = 2 ^ (h + Nat.log 2 (card X) + 5) := by ring
    exact_mod_cast this
  rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul] at key
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp key
  nlinarith

end
end Ari_102.PolynomialEliminationData.ResidueCoordinates
