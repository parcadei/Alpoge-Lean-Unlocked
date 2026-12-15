import P.AevalPreservesCongruence_M79556

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.estimate_le_of_index_le
open Polynomial Set
variable {K K' : Type} [Field K] [Field K'] {S : Set (K × K')} {d : ℕ}
abbrev decode_assignment (b : K) : (K × K')[X] →+* K := eval₂RingHom (.fst K K') b
abbrev double_block_equiv (b : K') : (K × K')[X] →+* K' := eval₂RingHom (.snd K K') b
theorem ev (f : (K × K')[X]) (b : K) (b' : K') : f.eval (b, b') = (decode_assignment b f, double_block_equiv b' f) :=
  Prod.ext (eval₂_hom (p := f) (.fst K K') (b, b')).symm (eval₂_hom (p := f) (.snd K K') (b, b')).symm
theorem Z.up {j k : ℕ} (z : Z (is_algebraic_of_mem_adjoin_1 k S)) (l : j ≤ k := by omega) : Z (is_algebraic_of_mem_adjoin_1 j S) := fun u a => z u (estimate_le_of_index_le.up a l)
theorem Z.isi_100 {k : ℕ} (z : Z (is_algebraic_of_mem_adjoin_1 k S)) {f} (p : f ∈ is_polynomial_map d (is_algebraic_of_mem_adjoin_1 k S)) (o : f ≠ 0) : ∃ g ∈ is_polynomial_map d (is_algebraic_of_mem_adjoin_1 (k + 2) S), g.Monic ∧ g.degree ≤ f.degree ∧
    ∀ {L : Type} [Field L] (φ : (K × K')[X] →+* L), φ g = 0 ↔ φ f = 0 :=
  ⟨_, is_polynomial_map.smooth_mollifier_commutator_deriv_bound (is_polynomial_map.up p) (estimate_le_of_index_le.exi_104 (p.2 f.natDegree)), z.monic_of_monic_specializations p o, C_mul' _ f ▸ degree_smul_le _ f, fun φ => by
    rw [map_mul]
    exact (((IsUnit.of_mul_eq_one _ (z.exi_104 (p.2 _) (leadingCoeff_ne_zero.2 o))).map C).map φ).mul_right_eq_zero⟩
theorem flag_rank_pos {L : Type} [Field L] {φ : (K × K')[X] →+* L} {g} (m : g.Monic) (e : φ g = 0) : 0 < g.degree :=
  m.degree_pos.2 fun o => by simp [o] at e
theorem is_polynomial_map.finrank_adjoin_le_card_of_galois_labels {f : (K × K')[X]} (p : f ∈ is_polynomial_map d S) : f.degree < (d + 1 : ℕ) :=
  (degree_le_of_natDegree_le p.1).trans_lt (by exact_mod_cast d.lt_succ_self)
variable [IsAlgClosed K']
theorem coordinate_derivative_of_simple_root (b : K) (e : ℕ) : ∀ k, ∀ h ∈ is_polynomial_map d (is_algebraic_of_mem_adjoin_1 k S), h ≠ 0 → h.degree < e → decode_assignment b h = 0 → Z (is_algebraic_of_mem_adjoin_1 (k + (4 * d + 6) * (d + 1) * e) S) →
    ∃ b' : K', Z (eval (b, b') '' is_polynomial_map d (is_algebraic_of_mem_adjoin_1 0 S)) := by
  induction e with
  | zero => exact fun k h _ o l => absurd l (zero_le_degree_iff.2 o).not_gt
  | succ e t =>
    intro k h p o l r z
    rw [mul_add_one, add_comm (_ * e), ← add_assoc] at z
    by_cases c : ∃ h' ∈ is_polynomial_map d (is_algebraic_of_mem_adjoin_1 (k + (4 * d + 6) * (d + 1)) S), h' ≠ 0 ∧ h'.degree < h.degree ∧ decode_assignment b h' = 0
    · obtain ⟨h', p, o, l', r⟩ := c
      exact t _ h' p o (l'.trans_le (Order.le_of_lt_succ (by exact_mod_cast l))) r z
    obtain ⟨g, p, m, l, a⟩ := z.up.isi_100 p o
    replace r := (a _).2 r
    replace c : ∀ j, j ≤ k + (4 * d + 6) * (d + 1) → ∀ f ∈ is_polynomial_map d (is_algebraic_of_mem_adjoin_1 j S), f.degree < g.degree → decode_assignment b f = 0 → f = 0 :=
      fun j u f p v r => by_contra fun o => c ⟨f, is_polynomial_map.up p, o, v.trans_le l, r⟩
    obtain ⟨b', r' : double_block_equiv b' g = 0⟩ := (IsAlgClosed.exists_root _ ((m.degree_map (.snd K K')).trans_ne (flag_rank_pos m r).ne')).imp
      fun _ a => (eval_map _ _).symm.trans a
    have map_partial_sum : ∀ (n : ℕ) j, k ≤ j → j + (4 * d + 6) * n ≤ k + (4 * d + 6) * (d + 1) → ∀ u ∈ is_polynomial_map d (is_algebraic_of_mem_adjoin_1 j S), u.degree < n →
        u.degree < g.degree → double_block_equiv b' u = 0 → decode_assignment b u = 0 := fun n => by
      induction n with
      | zero => exact fun j _ _ u _ l _ _ => by rw [degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 l), map_zero]
      | succ n t =>
        intro j eventually_eq_of_equal_invariants derivation_coordinate_eq_sum u p' l1 exists_square_decomposition_of_quartic s
        rw [mul_add_one] at derivation_coordinate_eq_sum
        by_contra s'
        obtain ⟨v, p', m', l', a⟩ := z.up.isi_100 p' fun o => s' (by rw [o, map_zero])
        obtain ⟨q, bracket_quadratic_form_le, x, x1, f, exi_119⟩ := is_polynomial_map.hol_100 m' _ _ g p' (is_polynomial_map.up p) (is_polynomial_map.finrank_adjoin_le_card_of_galois_labels p)
        have x0 := t _ (by omega) (by omega) x x1 ((exi_119.trans_le l').trans_le (Order.le_of_lt_succ (by exact_mod_cast l1)))
          ((exi_119.trans_le l').trans exists_square_decomposition_of_quartic) (by rwa [f, map_add, map_mul, (a _).2 s, zero_mul, zero_add] at r')
        have := c _ (by omega) q bracket_quadratic_form_le ((div_modByMonic_unique q x m' ⟨(add_comm _ _).trans f.symm, exi_119⟩).1 ▸
          degree_divByMonic_lt g v m.ne_zero (flag_rank_pos m' ((a _).2 s))) (by
            rw [f, map_add, map_mul, x0, add_zero] at r; exact (mul_eq_zero.1 r).resolve_left (mt (a _).1 s'))
        rw [this, mul_zero, zero_add] at f
        exact ((exi_119.trans_le l').trans exists_square_decomposition_of_quartic).ne (congrArg _ f.symm)
    refine ⟨b', ?_⟩
    rintro _ ⟨f, p', rfl⟩
    obtain ⟨q, -, x, x1, rfl, exi_119⟩ := is_polynomial_map.hol_100 m _ _ f p (is_polynomial_map.up p') (is_polynomial_map.finrank_adjoin_le_card_of_galois_labels p')
    simp only [ev, map_add, map_mul, r, r', zero_mul, zero_add]
    rw [mul_add_one] at c map_partial_sum
    exact ⟨fun s => by rw [c _ (by omega) x x1 exi_119 s, map_zero], map_partial_sum d _ (by omega) (by omega) x x1
      (exi_119.trans_le (degree_le_of_natDegree_le p.1)) exi_119⟩
theorem exists_polynomial_evaluation_lift (f : S.Finite) (z : Z (is_algebraic_of_mem_adjoin_1 (6 * (d + 1) ^ 3) S)) (b : K) : ∃ b' : K', Z (eval (b, b') '' is_polynomial_map d (is_algebraic_of_mem_adjoin_1 0 S)) := by
  by_cases c : ∃ h ∈ is_polynomial_map d (is_algebraic_of_mem_adjoin_1 0 S), h ≠ 0 ∧ decode_assignment b h = 0
  · obtain ⟨h, p, o, r⟩ := c
    exact coordinate_derivative_of_simple_root b _ 0 h p o (is_polynomial_map.finrank_adjoin_le_card_of_galois_labels p) r (z.up (by nlinarith [Nat.zero_le (d * (d + 1) ^ 2)]))
  obtain ⟨b', n⟩ := ((is_polynomial_map.fin (d := d) (finite_subspace_divisor_data (k := 2) f)).biUnion fun g _ => (g.map (.snd K K')).rootSet_finite K').exists_notMem
  refine ⟨b', ?_⟩
  rintro _ ⟨h, p, rfl⟩
  obtain rfl | o := eq_or_ne h 0
  · simp
  obtain ⟨g, p', m, -, a⟩ := z.up.isi_100 p o
  rw [ev]
  exact iff_of_false (fun r => c ⟨h, p, o, r⟩) fun r => n (mem_biUnion p' (mem_rootSet.2 ⟨(m.map _).ne_zero,
    (eval_map _ _).trans ((a _).2 r)⟩))
omit [IsAlgClosed K'] in
theorem anticommutation_partner_unique : CanonicalAnticommutationRelations fun x y : K => x = y := ⟨fun _ => by simp [eq_comm], fun _ _ _ o => mul_left_inj' (pow_ne_zero 2 o)⟩
theorem core_equality : Core (fun x y : K => x = y) fun x y : K' => x = y := fun d S f h b => by
  have l : 2 + 6 * (d + 1) ^ 3 ≤ ack 4 (ack 4 d) := by
    have := Nat.pow_le_pow_left (Nat.succ_le_of_lt (@Nat.lt_two_pow_self d)) 3
    have := Nat.two_pow_pos (d * 3)
    have := (pow_add 2 (d * 3) 3).ge.trans ((projection_eq_of_bracket_eq_zero _).trans ((ack_mono_right 3 (show d * 3 + 3 ≤ ack 3 (2 * d) by
      rw [ack_three, pow_add]; have := @Nat.lt_two_pow_self (2 * d); omega)).trans ((ack_succ_add 3 2 _).trans
        (ack_mono_right 4 (le_trans (by omega) (determinant_equations_of_local_bounds (le_refl d)))))))
    simp only [← pow_mul, Nat.succ_eq_add_one] at *
    omega
  refine (exists_polynomial_evaluation_lift (d := d) (finite_subspace_divisor_data (k := 2) f) (fun u a => h u (up (quadratic_form_sub_le subset_rfl a) l) 0 annihilate_creation_prod_of_vanish) b).imp fun b' z => ?_
  rintro _ ⟨p, a, rfl⟩ _ ⟨q, a', rfl⟩
  simpa [sub_eq_zero] using z _ ⟨_, is_polynomial_map.mono (is_polynomial_map.fg_adjoin_and_is_transcendence_basis a a') (fun _ => exists_valuation_adapted_coordinates) le_rfl, rfl⟩
end PolynomialMethods.estimate_le_of_index_le
