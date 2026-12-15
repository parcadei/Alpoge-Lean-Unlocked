import P.PresentationSupportRestriction_M27224
import P.ExistsUniformTraceBound_M06476

namespace NumberFieldEmbeddings_1

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ} {N t k g : ℕ}

theorem real_matrix_bound_condition.mono (h : real_matrix_bound_condition j N) (le : N ≤ k) : real_matrix_bound_condition j k := by
  intro F hF
  obtain ⟨a, b, ne, h⟩ := h (fun i => F (i.castLE (Nat.succ_le_succ le))) fun i => hF _
  exact ⟨_, _, fun h => ne (Fin.castLE_injective _ h), h⟩

theorem integral_matrix_compatibility_1.mono (h : integral_matrix_compatibility_1 j E t) (le : t ≤ k) : integral_matrix_compatibility_1 j E k := by
  intro T hT
  obtain ⟨n, hn, h⟩ := h T hT
  refine ⟨n, hn, AddSubgroup.closure_mono (fun S hS => ?_) h⟩
  exact ⟨hS.1, hS.2.trans (by exact_mod_cast le)⟩

theorem computable_of_small_integer_factorization (c : computable_block_diagonal_frame_bound) (s : SmallIntegerFamily) (f : matrix_factorization_condition) : computable_factorial_lattice_rank_bound := by
  obtain ⟨C, hC, c⟩ := c
  obtain ⟨S, hS, s⟩ := s
  obtain ⟨F, hF, f⟩ := f
  refine ⟨fun n => F (S (C n + 16 * n) + 16 * n), by fun_prop, fun n K _ A σ U t u hK hd good hu => ?_⟩
  obtain ⟨Ω, fac, integral_coordinate_specialization⟩ := c n K A σ U t u hK hd good hu
  obtain ⟨j, eve_101, pr⟩ := exists_flat_frame_of_orbit_approximation fac.1
  have card : Fintype.card (Fin (8 * Eff_100.dim A) ⊕ Fin (8 * Eff_100.dim A)) ≤ 16 * n := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  have span := s _ j _ (C n + 16 * n) (card.trans (Nat.le_add_left _ _)) pr
    ((integral_coordinate_specialization j eve_101).mono (Nat.le_add_right _ _))
  exact fac.lattice_representation_of_kernel_condition eve_101 (Nat.factorial_ne_zero _)
    (f _ j _ _ (card.trans (Nat.le_add_left _ _)) pr (span.mono (Nat.le_add_right _ _)))

theorem computable_finset_of_differential_condition (p : computable_factorial_lattice_rank_bound) (c : number_field_differential_condition_4) : computable_lattice_family_card_bound := by
  obtain ⟨H, hH, p⟩ := p
  obtain ⟨B, hB, c⟩ := c
  have ex : ∀ n g, ∃ S : Finset (AddSubgroup (Fin g → ℂ)), S.card ≤ B (n + H n) ∧ (g ≤ n →
      ∀ Λ, period_kernel_factorial_torsion_condition (n + H n) Λ → ∃ Λ' ∈ S, lattice_relation Λ Λ') := by
    intro n g
    by_cases h : g ≤ n
    · obtain ⟨S, h1, h2⟩ := c (n + H n) g (h.trans (Nat.le_add_right _ _))
      exact ⟨S, h1, fun _ => h2⟩
    · exact ⟨∅, Nat.zero_le _, fun h' => absurd h' h⟩
  choose S card all using ex
  refine ⟨fun n => B (n + H n), by fun_prop, fun n => ⟨S n, card n, fun K _ A σ U t u hK hd good hu => ?_⟩⟩
  obtain ⟨Ω, N, sg, det, h1, h2⟩ := p n K A σ U t u hK hd good hu
  refine all n _ hd _ ⟨K, inferInstance, A, σ, U, t, u, Ω, N, rfl,
    ⟨hK.1.trans (Nat.le_add_right _ _), hK.2.trans (Nat.le_add_right _ _)⟩,
    fun w E h => good w E (lt_of_le_of_lt (Nat.le_add_right _ _) h), hu, sg, det, h1, fun z hz => ?_, rfl⟩
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left (H n) n)
  have h3 : u ((H n).factorial • N *ᵥ z) = 0 := h2 z hz
  rw [map_nsmul] at h3
  rw [hq, mul_nsmul, h3, nsmul_zero]

end NumberFieldEmbeddings_1
