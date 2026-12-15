module
public import P.EtaleSolution_M97702
public import P.DualNumberMapApply_M33139

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open Module MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

private theorem aeval_dual_numbers {R : Type} [CommRing R] [Algebra k R] (ξ coordinate_values : Fin (r + 1) → R)
    (p : MvPolynomial (Fin (r + 1)) k) :
    aeval (fun m => inl (ξ m) + inr (coordinate_values m) : Fin (r + 1) → DualNumber R) p =
      inl (aeval ξ p) + inr (∑ n, aeval ξ (pderiv n p) * coordinate_values n) := by
  induction p using MvPolynomial.induction_on with
  | C a => ext <;> simp [algebraMap_eq_inl']
  | add p q hp hq => rw [map_add, hp, hq]; ext <;> simp [Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    rw [map_mul, hp, aeval_X]
    ext
    · simp
    · simp only [snd_mul, snd_add, snd_inl, snd_inr, fst_add, fst_inl, fst_inr, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, Derivation.leibniz, pderiv_X, Pi.single_apply, map_add, map_mul, aeval_X, add_zero, zero_add,
        apply_ite (aeval ξ), map_zero, map_one, mul_add, add_mul, Finset.sum_add_distrib, ite_mul, mul_ite, one_mul,
        zero_mul, mul_zero, mul_one, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum, Finset.sum_mul]
      rw [add_comm]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun x _ => by ring)

namespace AdditiveGroupFunctorLift
variable {T : PolynomialGroupFunctor ρ} {t : ℕ} {E : AdditiveGroupFunctorLift T t}

private def dual_number_unit {R : Type} [CommRing R] (w : R) : (DualNumber R)ˣ where
  val := inl 1 + inr w
  inv := inl 1 - inr w
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

private def dual_number_scale_map (R : Type) [CommRing R] [Algebra k R] (w : R) : DualNumber k →ₐ[k] DualNumber R :=
  prime_ring_polynomial_factorization_condition.derivation_of_leibniz_2 ((Algebra.ofId k R).comp (fstHom k k k)) (fun u => algebraMap k R u.snd * w)
    (fun a b => by simp [add_mul]) (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl'])

private theorem dual_number_map_apply_1 (R : Type) [CommRing R] [Algebra k R] (w : R) (u : DualNumber k) :
    dual_number_scale_map R w u = inl (algebraMap k R u.fst) + inr (algebraMap k R u.snd * w) := rfl

private theorem map_dual_number_unit (R : Type) [CommRing R] [Algebra k R] (w : R) :
    Units.map (dual_number_scale_map (k := k) R w : DualNumber k →* DualNumber R) (dual_number_unit (1 : k)) = dual_number_unit w := by
  apply Units.ext
  ext <;> simp [dual_number_unit, dual_number_map_apply_1]

private theorem dual_number_unit_decomposition {R : Type} [CommRing R] [Algebra k R] (u : (DualNumber R)ˣ) :
    u / Units.map (((inlAlgHom k R R).comp (fstHom k R R) : DualNumber R →ₐ[k] DualNumber R) :
      DualNumber R →* DualNumber R) u =
      dual_number_unit ((u : DualNumber R).snd * ((u⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst) := by
  apply Units.ext
  have hu : ((u⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst * (u : DualNumber R).fst = 1 := by
    rw [← fst_mul, Units.inv_mul, fst_one]
  rw [div_eq_mul_inv, Units.val_mul, Units.coe_map_inv]
  ext
  · simp [dual_number_unit]; linear_combination hu
  · simp [dual_number_unit, mul_comm]

private theorem unit_or_inverse_one {R : Type} [CommRing R] (ε : Option (Fin t × Bool)) :
    unit_or_inverse (1 : Fin t → Rˣ) ε = 1 := by
  rcases ε with _ | ⟨j, _ | _⟩ <;> simp [unit_or_inverse]

namespace AffineChartSections
variable (D : E.AffineChartSections) {n : ℕ} {ρ' : Fin n → MvPolynomial (Fin (polynomial_order_bound_1 r t + 1)) k}

private theorem etale_solution_section_add_units {R : Type} [CommRing R] [Algebra k R] (b : Fin (r + 1))
    (x : {x : Fin (r + 1) → R // x b = 1 ∧ ∀ i, aeval x (ρ i) = 0}) (u : Fin t → Rˣ) :
    D.EtaleSolution (D.sec b R x + E.witt_transform_of_linear_independent (.ofMul u)) ((index r t).symm (b, b, none)) (D.exists_embedding_tensor_retraction b x.1 u) := by
  refine ⟨Or.inl (by simp [admissible_order]), ?_⟩
  have hidx : (index r t ((index r t).symm (b, b, none))).1 = b := by simp
  have key : ∀ (b' : Fin (r + 1)) (hb : b' = b) (h' : x.1 b' = 1 ∧ ∀ i, aeval x.1 (ρ i) = 0),
      D.sec b R x = D.sec b' R ⟨x.1, h'⟩ := by
    rintro _ rfl _; rfl
  have hat : T.EtaleSolution (E.proj (D.sec b R x + E.witt_transform_of_linear_independent (.ofMul u))) (index r t ((index r t).symm (b, b, none))).1 x.1 := by
    rw [hidx, map_add, (E.exact _).2 ⟨_, rfl⟩, add_zero]
    exact D.proj_sec_etale_solution b R x
  refine ⟨x.1, u, hat, congrArg (· + _) (key _ hidx _), ?_⟩
  rw [hidx]

private theorem section_coordinate_one_eq_aeval (b : Fin (r + 1)) {R : Type} [CommRing R] [Algebra k R] (x : Fin (r + 1) → R)
    (m : Fin (polynomial_order_bound_1 r t + 1)) :
    D.exists_embedding_tensor_retraction b x 1 m = aeval x (X (index r t m).2.1 * D.H b (index r t m).1 (index r t m).2.2) := by
  simp [exists_embedding_tensor_retraction, unit_or_inverse_one]

private theorem exists_coordinate_at_identity (hT : ∀ j, T.AnalyticGroupCoordinatesAtOne j) (hV : D.witt_growth_condition ρ') (hC : D.CutOutInWeight_1 ρ')
    {o : Fin (polynomial_order_bound_1 r t + 1)} {e : Fin (polynomial_order_bound_1 r t + 1) → k}
    (h0 : (D.group hT hV hC).EtaleSolution (0 : E.WittCoordinateLift k) o e) (j : Fin t) :
    ∃ κ : Fin (polynomial_order_bound_1 r t + 1) → k, (D.group hT hV hC).EtaleSolution
      (E.witt_transform_of_linear_independent (.ofMul (Pi.mulSingle j (dual_number_unit (1 : k))))) o fun a => inl (e a) + inr (κ a) := by
  set G := D.group hT hV hC
  have h1 : (fun i => Units.map (fstHom k k k : DualNumber k →* k) ((Pi.mulSingle j (dual_number_unit (1 : k)) : Fin t → (DualNumber k)ˣ) i)) = 1 := by
    funext i
    by_cases hij : i = j
    · subst hij; apply Units.ext; simp [dual_number_unit]
    · simp [Pi.mulSingle_apply, hij]
  have hz : E.map (fstHom k k k) (E.witt_transform_of_linear_independent (.ofMul (Pi.mulSingle j (dual_number_unit (1 : k))))) = 0 := by
    rw [E.map_units_compatibility, h1, ofMul_one, map_zero]
  have h_loc_23187 : G.EtaleSolution (G.map (fstHom k k k) (E.witt_transform_of_linear_independent (.ofMul (Pi.mulSingle j (dual_number_unit (1 : k)))))) o e := by
    change G.EtaleSolution (E.map (fstHom k k k) _) o e
    rw [hz]; exact h0
  obtain ⟨y, hy⟩ := prime_ring_polynomial_factorization_condition.exists_etale_solution_lift G (fstHom k k k) (fun u => ⟨inl u, rfl⟩)
    (fun s hs => prime_ring_polynomial_factorization_condition.nilpotent_of_fst_eq_zero hs) _ ⟨e, h_loc_23187⟩
  have hfst := prime_ring_polynomial_factorization_condition.etale_solution_unique G (G.etale_solution_map_iff (fstHom k k k) hy) h_loc_23187
  refine ⟨fun a => (y a).snd, prime_ring_polynomial_factorization_condition.etale_solution_congr_1 G hy (funext fun a => ?_)⟩
  have := congrFun hfst a
  ext <;> simp_all

private theorem identity_coordinate_relations (hT : ∀ j, T.AnalyticGroupCoordinatesAtOne j) (hV : D.witt_growth_condition ρ') (hC : D.CutOutInWeight_1 ρ')
    {o : Fin (polynomial_order_bound_1 r t + 1)} {e : Fin (polynomial_order_bound_1 r t + 1) → k}
    (h0 : (D.group hT hV hC).EtaleSolution (0 : E.WittCoordinateLift k) o e) {κ : Fin t → Fin (polynomial_order_bound_1 r t + 1) → k}
    (hκ : ∀ j, (D.group hT hV hC).EtaleSolution (E.witt_transform_of_linear_independent (.ofMul (Pi.mulSingle j (dual_number_unit (1 : k))))) o
      fun a => inl (e a) + inr (κ j a))
    {R : Type} [CommRing R] [Algebra k R] (w : Fin t → R) :
    (D.group hT hV hC).EtaleSolution (E.witt_transform_of_linear_independent (.ofMul fun i => dual_number_unit (w i))) o
      fun a => inl (algebraMap k R (e a)) + inr (∑ j, algebraMap k R (κ j a) * w j) := by
  set G := D.group hT hV hC
  have ht := prime_ring_polynomial_factorization_condition.lifting_condition_of_etale_solution G h0
  have key : ∀ s : Finset (Fin t), G.EtaleSolution (E.witt_transform_of_linear_independent (.ofMul fun i => if i ∈ s then dual_number_unit (w i) else 1)) o
      fun a => inl (algebraMap k R (e a)) + inr (∑ j ∈ s, algebraMap k R (κ j a) * w j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, if_false, Finset.sum_empty]
      rw [show (Additive.ofMul fun _ : Fin t => (1 : (DualNumber R)ˣ)) = 0 from ofMul_one, map_zero]
      exact prime_ring_polynomial_factorization_condition.etale_solution_congr_1 G (prime_ring_polynomial_factorization_condition.zero_etale_solution G h0 _) (funext fun a => by ext <;> simp [algebraMap_eq_inl'])
    | insert j s hj ih =>
      have hsplit : (fun i => if i ∈ insert j s then dual_number_unit (w i) else 1) =
          (fun i => if i ∈ s then dual_number_unit (w i) else 1) *
            fun i => Units.map (dual_number_scale_map (k := k) R (w j) : DualNumber k →* DualNumber R) ((Pi.mulSingle j (dual_number_unit (1 : k)) : Fin t → (DualNumber k)ˣ) i) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp [hj, map_dual_number_unit]
        · simp [hij, Pi.mulSingle_apply]
      rw [hsplit, ofMul_mul, map_add, ← E.map_units_compatibility]
      have h2 := prime_ring_polynomial_factorization_condition.etale_solution_congr_1 G (G.etale_solution_map_iff (dual_number_scale_map (k := k) R (w j)) (hκ j))
        (funext fun a => by simp [dual_number_map_apply_1] :
          (fun a => dual_number_scale_map  (k := k) R (w j) (inl (e a) + inr (κ j a))) =
            fun a => inl (algebraMap k R (e a)) + inr (algebraMap k R (κ j a) * w j))
      exact prime_ring_polynomial_factorization_condition.etale_solution_congr_1 G (ht R _ _ _ _ ih h2) (funext fun a => by rw [Finset.sum_insert hj, add_comm (algebraMap k R (κ j a) * w j)])
  have := key Finset.univ
  simp only [Finset.mem_univ, if_true] at this
  exact this

theorem exists_equivariant_polarization (hT : ∀ j, T.AnalyticGroupCoordinatesAtOne j) (hV : D.witt_growth_condition ρ') (hC : D.CutOutInWeight_1 ρ') {o : Fin (polynomial_order_bound_1 r t + 1)}
    {e : Fin (polynomial_order_bound_1 r t + 1) → k} (h0 : (D.group hT hV hC).EtaleSolution (0 : E.WittCoordinateLift k) o e)
    {c : Fin (polynomial_order_bound_1 r t + 1) → Fin (polynomial_order_bound_1 r t + 1) → Fin (polynomial_order_bound_1 r t + 1) →
      MvPolynomial (Fin (polynomial_order_bound_1 r t + 1)) k}
    (h_loc_6271 : (D.group hT hV hC).structure_polynomial_condition o e c) (a : Fin (polynomial_order_bound_1 r t + 1)) (l : Fin (r + 1)) :
    ∃ (P : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (κ : Fin t → k),
      ∀ (R : Type) [CommRing R] [Algebra k R] (ξ coordinate_values : Fin (r + 1) → R) (U : Fin t → (DualNumber R)ˣ),
        ξ l = 1 → coordinate_values l = 0 → (∀ i, aeval (fun m => inl (ξ m) + inr (coordinate_values m) : Fin (r + 1) → DualNumber R) (ρ i) = 0) →
        ∑ m, aeval (fun m => (D.exists_embedding_tensor_retraction l (fun m => inl (ξ m) + inr (coordinate_values m)) U m).fst)
            (c a ((index r t).symm (l, l, none)) m) * (D.exists_embedding_tensor_retraction l (fun m => inl (ξ m) + inr (coordinate_values m)) U m).snd =
          ∑ m, aeval ξ (P m) * coordinate_values m +
            ∑ j, algebraMap k R (κ j) * ((U j : DualNumber R).snd * (((U j)⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst) := by
  choose κ hκ using fun j => exists_coordinate_at_identity D hT hV hC h0 j
  set G := D.group hT hV hC
  set c0 := (index r t).symm (l, l, none)
  set Y : Fin (polynomial_order_bound_1 r t + 1) → MvPolynomial (Fin (r + 1)) k :=
    fun m => X (index r t m).2.1 * D.H l (index r t m).1 (index r t m).2.2 with hY
  refine ⟨fun n => ∑ m, bind₁ Y (c a c0 m) * pderiv n (Y m), fun j => κ j a, ?_⟩
  intro R _ _ ξ coordinate_values U hl hl' hρ
  set variable_dvd_sub_constant_1 : Fin (r + 1) → DualNumber R := fun m => inl (ξ m) + inr (coordinate_values m) with h_arg_8287
  have hxd : variable_dvd_sub_constant_1 l = 1 ∧ ∀ i, aeval variable_dvd_sub_constant_1 (ρ i) = 0 := ⟨by simp [variable_dvd_sub_constant_1, hl, hl'], hρ⟩
  let π : DualNumber R →ₐ[k] DualNumber R := (inlAlgHom k R R).comp (fstHom k R R)
  have hπ : ∀ v, π v = inl v.fst := fun v => rfl
  have h_cont_63 : ∀ u : Fin t → (DualNumber R)ˣ, G.EtaleSolution (D.sec l _ ⟨variable_dvd_sub_constant_1, hxd⟩ + E.witt_transform_of_linear_independent (.ofMul u) -
      E.map π (D.sec l _ ⟨variable_dvd_sub_constant_1, hxd⟩ + E.witt_transform_of_linear_independent (.ofMul u))) o fun a => inl (algebraMap k R (e a)) +
        inr (∑ m, aeval (fun m => (D.exists_embedding_tensor_retraction l variable_dvd_sub_constant_1 u m).fst) (c a c0 m) * (D.exists_embedding_tensor_retraction l variable_dvd_sub_constant_1 u m).snd) := by
    intro u
    have hP := etale_solution_section_add_units D l ⟨variable_dvd_sub_constant_1, hxd⟩ u
    refine h_loc_6271 R c0 _ _ _ _ (prime_ring_polynomial_factorization_condition.etale_solution_congr_1 G hP (funext fun m => (inl_fst_add_inr_snd_eq _).symm)) ?_
    exact prime_ring_polynomial_factorization_condition.etale_solution_congr_1 G (G.etale_solution_map_iff π hP) (funext fun m => hπ _)
  have h1 := h_cont_63 U
  have hS := h_cont_63 1
  rw [ofMul_one, map_zero, add_zero] at hS
  have hB : G.EtaleSolution (E.witt_transform_of_linear_independent (.ofMul U) - E.map π (E.witt_transform_of_linear_independent (.ofMul U))) o fun a => inl (algebraMap k R (e a)) +
      inr (∑ j, algebraMap k R (κ j a) *
        ((U j : DualNumber R).snd * (((U j)⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst)) := by
    have hU : E.witt_transform_of_linear_independent (.ofMul U) - E.map π (E.witt_transform_of_linear_independent (.ofMul U)) = E.witt_transform_of_linear_independent (.ofMul fun i =>
        dual_number_unit ((U i : DualNumber R).snd * (((U i)⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst)) := by
      rw [E.map_units_compatibility, ← map_sub, ← ofMul_div]
      congr 1
      congr 1
      funext i
      rw [Pi.div_apply]
      exact dual_number_unit_decomposition (U i)
    rw [hU]
    exact identity_coordinate_relations D hT hV hC h0 hκ _
  have hsum := prime_ring_polynomial_factorization_condition.lifting_condition_of_etale_solution G h0 R _ _ _ _ hS hB
  have heq : D.sec l _ ⟨variable_dvd_sub_constant_1, hxd⟩ + E.witt_transform_of_linear_independent (.ofMul U) - E.map π (D.sec l _ ⟨variable_dvd_sub_constant_1, hxd⟩ + E.witt_transform_of_linear_independent (.ofMul U)) =
      (D.sec l _ ⟨variable_dvd_sub_constant_1, hxd⟩ - E.map π (D.sec l _ ⟨variable_dvd_sub_constant_1, hxd⟩)) +
        (E.witt_transform_of_linear_independent (.ofMul U) - E.map π (E.witt_transform_of_linear_independent (.ofMul U))) := by
    rw [map_add]; abel
  have h2 := congrArg TrivSqZeroExt.snd
    (congrFun (prime_ring_polynomial_factorization_condition.etale_solution_unique G h1 ((congrArg (fun P => G.EtaleSolution P o _) heq).mpr hsum)) a)
  simp only [snd_add, snd_inl, snd_inr, zero_add] at h2
  rw [h2]
  congr 1
  have hc : ∀ m, D.exists_embedding_tensor_retraction l variable_dvd_sub_constant_1 1 m = inl (aeval ξ (Y m)) + inr (∑ n, aeval ξ (pderiv n (Y m)) * coordinate_values n) :=
    fun m => by rw [section_coordinate_one_eq_aeval, aeval_dual_numbers]
  have hb : ∀ p, aeval (fun m => aeval ξ (Y m)) p = aeval ξ (bind₁ Y p) := fun p => (aeval_bind₁ _ _ _).symm
  simp only [hc, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add, hb]
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end AffineChartSections
end AdditiveGroupFunctorLift
end Corollaries_1.LogCotangent_1
