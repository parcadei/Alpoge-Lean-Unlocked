import P.IsDedekindOrder_M64888
import P.CoeffNatAbsSumEqOfSupportSubset_M68163

noncomputable section

namespace w_arith.EffectiveForm_1

open ValuedFieldExtensions_5 ValuedFieldExtensions_5.valued_extension_condition Module NumberField DynamicalSetting_1 MvPolynomial
open scoped Classical

namespace principal_ideal_of_factorization_and_derivation

theorem comp {F : Type} [Field F] [Algebra F base_field] {s r r' : ℕ} {b : Fin s → base_field}
    {u : Fin r' → Fin s → base_field} {η : ℝ} (h : EquivariantHeightBounds F b u η) (σ : Fin r → Fin r') : EquivariantHeightBounds F b (fun a => u (σ a)) η where
  modular_action_equivariance γ i j e a := h.modular_action_equivariance γ i j e (σ a)
  inf τ a := h.inf τ (σ a)
  fin v wed_100 p hp hl := by
    obtain ⟨⟨ρ, c, h1, h2, h3⟩, h4, h5, abv_100⟩ := h.fin v wed_100 p hp hl
    exact ⟨⟨fun a => ρ (σ a), c, fun a => h1 _, h2, fun a => h3 _⟩, fun a => h4 _, fun a => h5 _, fun a => abv_100 _⟩

theorem con_101 (hC : valued_extension_condition.uniform_derivation_property) (d s : ℕ) (ε : ℝ) (x y : ℕ → ℕ) (homogeneous_relation_matrix : Monotone x)
    (hD : ∀ (n : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)), (∀ p ∈ A, primrec_homogeneous_vanishing_bound p ≤ x n) →
      ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ (∀ k, ∀ p ∈ Z k, primrec_homogeneous_vanishing_bound p ≤ y n) ∧
        number_field_descent fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → base_field, FieldPointFunctor F b →
          ∃ (r : ℕ) (u : Fin r → Fin s → base_field), AdmissibleScale b u A Z ∧ EquivariantHeightBounds F b u (ε * (ht b + 1)))
    (hV : ∀ (k : ℕ) (q : MvPolynomial (Fin k) ℤ), q ≠ 0 → ∃ Y : Finset (MvPolynomial (Fin k) ℤ),
      (∀ n, primrec_homogeneous_vanishing_bound q ≤ y n → ∀ q' ∈ Y, primrec_homogeneous_vanishing_bound q' ≤ x (n + 1)) ∧
        ∀ b : Fin k → base_field, aeval b q = 0 → ∃ q' ∈ Y, aeval b q' = 0 ∧ prime_factors_at_chart b q' ≠ 0) (k : ℕ) : ∀ n, n + k = s →
    ∀ Q : Finset (Fin n → MvPolynomial (Fin s) ℤ), (∀ p ∈ Q, ∀ j, primrec_homogeneous_vanishing_bound (p j) ≤ x n) →
      ∃ P : Finset (Σ n, Fin n → MvPolynomial (Fin s) ℤ), (∀ p ∈ P, ∀ j, primrec_homogeneous_vanishing_bound (p.2 j) ≤ x s) ∧
      number_field_descent fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → base_field, FieldPointFunctor F b → ∀ p ∈ Q, (∀ j, aeval b (p j) = 0) →
        LinearIndependent base_field (fun j => prime_factors_at_chart b (p j)) →
        ∃ p ∈ P, ∃ (r : ℕ) (u : Fin r → Fin s → base_field), polynomial_direction_condition_1 p.2 b u ∧ EquivariantHeightBounds F b u (ε * (ht b + 1)) := by
  have im : ∀ n ≤ s, ∀ Q : Finset (Fin n → MvPolynomial (Fin s) ℤ), (∀ p ∈ Q, ∀ j, primrec_homogeneous_vanishing_bound (p j) ≤ x n) →
      ∀ p ∈ (Q.image fun p => ⟨n, p⟩ : Finset (Σ n, Fin n → MvPolynomial (Fin s) ℤ)), ∀ j, primrec_homogeneous_vanishing_bound (p.2 j) ≤ x s := by
    intro n hn Q hQ p hp
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
    exact fun j => (hQ p' hp' j).trans (homogeneous_relation_matrix hn)
  induction k with
  | zero =>
    intro n hn Q hQ
    refine ⟨Q.image fun p => ⟨n, p⟩, im n (by omega) Q hQ, fun F _ _ _ _ b _ p hp h0 hi =>
      ⟨⟨n, p⟩, Finset.mem_image_of_mem _ hp, 0, Fin.elim0,
      ⟨hn, linearIndependent_empty_type, hi, fun j => ⟨h0 j, fun a => a.elim0⟩⟩, fun _ _ _ _ a => a.elim0,
      fun _ a => a.elim0, fun v _ _ _ _ => ⟨⟨Fin.elim0, 0, fun a => a.elim0, fun _ => by simp, fun a => a.elim0⟩,
        fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩⟩⟩
  | succ k ih =>
    intro n hn Q hQ
    obtain ⟨Z, int_109, hZc, H⟩ := hD n (Q.biUnion fun p => Finset.univ.image p) fun q hq => by
      obtain ⟨p, hp, hq⟩ := Finset.mem_biUnion.1 hq
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      exact hQ p hp j
    choose! Y h_exists_169 hY using hV (k + 1)
    obtain ⟨P, hPc, hP⟩ := ih (n + 1) (by omega) (Q.biUnion fun p => Finset.univ.biUnion fun T : Fin (k + 1) → Fin s =>
      (Z (k + 1)).biUnion fun q => (Y q).image fun q' => Fin.cons (rename T q') p) fun p' hp' => by
        obtain ⟨p, hp, hp'⟩ := Finset.mem_biUnion.1 hp'
        obtain ⟨T, -, hp'⟩ := Finset.mem_biUnion.1 hp'
        obtain ⟨q, hq, hp'⟩ := Finset.mem_biUnion.1 hp'
        obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hp'
        exact Fin.cases ((PolynomialSpecialization_1.vanishing_bound_rename_le T q').trans (h_exists_169 q (fun h => int_109 _ (h ▸ hq)) n (hZc _ q hq) q' hq'))
          fun j => (hQ p hp j).trans (homogeneous_relation_matrix (Nat.le_succ n))
    refine ⟨P ∪ Q.image fun p => ⟨n, p⟩, fun p hp => (Finset.mem_union.1 hp).elim (hPc p) (im n (by omega) Q hQ p),
      fun F _ _ _ hd b hb p hp h0 hi => ?_⟩
    obtain ⟨r', u, ⟨h1, h2⟩, hm⟩ := H F hd b hb
    obtain ⟨r, T, hT, hr, hy⟩ := (hC base_field s).1 n _ hi
    obtain rfl : r = k + 1 := by omega
    rcases h2 (k + 1) (by omega) T with ⟨q, hq, tan_101⟩ | h3
    · obtain ⟨q', hq', h4, h5⟩ := hY q (fun h => int_109 _ (h ▸ hq)) _ tan_101
      have abv_100 := hy (prime_factors_at_chart b (rename T q')) (fun h => h5 (funext fun i => by
        have := congrFun h (T i)
        rwa [prime_factors_at_chart, pderiv_rename hT, aeval_rename] at this)) fun i hi => by
          rw [prime_factors_at_chart, pderiv_eq_zero_of_notMem_vars fun h => ?_, map_zero]
          obtain ⟨j, _, rfl⟩ := mem_vars_rename T q' h
          exact hi ⟨j, rfl⟩
      obtain ⟨p', hp', h7⟩ := hP F hd b hb (Fin.cons (rename T q') p) (Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_biUnion.2
        ⟨T, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨q, hq, Finset.mem_image_of_mem _ hq'⟩⟩⟩)
        (Fin.cases (by rw [Fin.cons_zero, aeval_rename]; exact h4) fun j => h0 j)
        (by convert abv_100 using 2 with j; exact Fin.cases rfl (fun _ => rfl) j)
      exact ⟨p', Finset.mem_union_left _ hp', h7⟩
    · obtain ⟨σ, hσ⟩ := (hC base_field s).2 _ _ u T h3
      exact ⟨⟨n, p⟩, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp), k + 1, fun a => u (σ a),
        ⟨hr, hσ, hi, fun j => ⟨h0 j, fun a => h1 _ _ (Finset.mem_biUnion.2
          ⟨p, hp, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩) (h0 j)⟩⟩, comp hm σ⟩

end principal_ideal_of_factorization_and_derivation

theorem dedekind_ideal_condition_holds_2 : principal_ideal_of_factorization_and_derivation := by
  rintro ⟨continuous_dbar_norm_sq_sum, ⟨compact_domain_coordinate_bound, self_pairing_eq_one_of_not_isomorphic, -, number_field_log_bound⟩, hD⟩ ⟨is_adic_complete_span_singleton, ⟨h_loc_14134, eventually_weighted_matrix_condition, mem_range_iff_mul_vec_eq, h_loc_5738⟩, hV⟩ hC
  have packing_degree_bound_1 : SublatticeShiftAndTailConditions compact_domain_coordinate_bound := .bounded_sum_of_computable self_pairing_eq_one_of_not_isomorphic
  have tV : SublatticeShiftAndTailConditions h_loc_14134 := .bounded_sum_of_computable eventually_weighted_matrix_condition
  obtain ⟨H, packing_polynomial_bound, -, hH⟩ := SublatticeShiftAndTailConditions.iterate (G := fun c => c + h_loc_14134 (compact_domain_coordinate_bound c)) (by fun_prop)
  refine ⟨fun p => H (sz p), packing_polynomial_bound.comp SublatticeShiftAndTailConditions.id'.size, fun d s ε hε => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = sz (d, s, exi_112 ε) := ⟨_, rfl⟩
  have hm' : m = d + (s + sz (exi_112 ε)) := hm
  let x : ℕ → ℕ := fun n => Nat.rec 0 (fun _ t => t + m + h_loc_14134 (compact_domain_coordinate_bound (t + m))) n
  have xs : ∀ n, x (n + 1) = x n + m + h_loc_14134 (compact_domain_coordinate_bound (x n + m)) := fun _ => rfl
  obtain ⟨P, hPc, hP⟩ := principal_ideal_of_factorization_and_derivation.con_101 hC d s ε x (fun n => compact_domain_coordinate_bound (x n + m))
    (monotone_nat_of_le_succ fun n => by rw [xs]; omega)
    (fun n A hA => by
      obtain ⟨Z, h1, h2, h3⟩ := hD d s A ε hε (x n) hA
      refine ⟨Z, h1, fun k p hp => (h2 k p hp).trans ((number_field_log_bound _).trans_eq (congrArg compact_domain_coordinate_bound ?_)), h3⟩
      show d + (s + (x n + sz (exi_112 ε))) = _
      omega)
    (fun k q hq => by
      obtain ⟨Y, h1, h2⟩ := hV k q hq
      exact ⟨Y, fun n hn q' hq' => (h1 q' hq').trans ((h_loc_5738 _).trans ((mem_range_iff_mul_vec_eq hn).trans (Nat.le_add_left _ _))), h2⟩)
    s 0 (zero_add s) {Fin.elim0} fun _ _ j => j.elim0
  refine ⟨P, fun p hp j => (hPc p hp j).trans ?_, fun F _ _ _ hd b hb =>
    hP F hd b hb _ (Finset.mem_singleton_self _) (fun j => j.elim0) linearIndependent_empty_type⟩
  beta_reduce
  rw [← hm]
  exact hH x s m (by omega) (Nat.zero_le _) fun i _ => ⟨x i + m, le_rfl, (xs i).le⟩

end w_arith.EffectiveForm_1
