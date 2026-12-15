import P.IsHomogeneousBindBihomogeneous_M93265
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AlgebraicCoordinates_1.admissible_local_sections
open MvPolynomial hiding funext
open Module NumberFieldPolynomials_1
open E291425 (base_field GeneratedDegreeBound CommonFormallyEtaleHypersurfaceChart)
noncomputable section
variable {L I : Type} [Field L]

def plane_map_condition (ψ : (Fin 2 → L) → Fin 2 → L) (s : Fin 2 → L) : Prop := ∃ (G : MvPolynomial (Fin 2) L) (e : ℕ) (k : ℕ → ℕ),
  G.IsHomogeneous e ∧ G ≠ 0 ∧ StrictMono k ∧ ∀ i, eval (ψ^[k i] s) G = 0
def satisfies_polynomial_system_1 (R : Finset I) (P : I → MvPolynomial polynomial_jacobian_condition_1 L) (y : Fin 3 → L) (s : Fin 2 → L) : Prop :=
  ∀ i ∈ R, eval (Sum.elim y s) (P i) = 0

theorem exists_uniform_binary_form_bound (pp : ArithmeticPolynomial_2.binary_map_point_card_bound) {d : ℕ} (d2 : 2 ≤ d) : ∃ B k : ℕ, ∀ (E : Type) [Field E] [NumberField E]
    (τ : E →+* base_field) (ψ : Fin 2 → MvPolynomial (Fin 2) base_field), (∀ i, (ψ i).IsHomogeneous d) →
    (∀ s, (∀ i, eval s (ψ i) = 0) → s = 0) → (∀ i α, ∃ a, τ a = (ψ i).coeff α) → ∃ T : Finset (Fin 2 → base_field),
      T.card ≤ B * finrank ℚ E ^ k + 1 ∧ (∀ c ∈ T, c ≠ 0) ∧ ∀ s, (∀ i, ∃ a, τ a = s i) →
        plane_map_condition (fun s i => eval s (ψ i)) s → ∃ c ∈ T, ∑ i, c i * s i = 0 := by
  obtain ⟨B, k, pp⟩ : ∃ B k : ℕ, ∀ (E : Type) [Field E] [NumberField E] (r : HomogeneousBinaryMap E d) (T : Finset (Option E)),
    (∀ x ∈ T, binary_map_point_condition r x) → T.card ≤ B * finrank ℚ E ^ k := ⟨_, _, pp d d2⟩
  refine ⟨B, k, fun E _ _ τ ψ hom nz mem => ?_⟩
  classical
  choose h_loc_16503 e0 using fun i => (mem_range_map_iff_coeffs_subset (f := τ) (x := ψ i)).2 fun a q => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 q
    exact mem i α
  obtain rfl : (fun i => map τ (h_loc_16503 i)) = ψ := funext e0
  let g : DifferentialLieComparison E 1 d := ⟨h_loc_16503, fun i => (hom i).of_map τ.injective, fun y w => funext fun i => by
    let _ := τ.toAlgebra
    let ρ : AlgebraicClosure E →ₐ[E] base_field := IsAlgClosed.lift
    refine (map_eq_zero ρ).1 (congrFun (nz (fun i => ρ (y i)) fun i => (eval_map _ _ _).trans ?_) i)
    exact (comp_aeval_apply y ρ _).symm.trans ((congrArg ρ (w i)).trans (map_zero ρ))⟩
  obtain ⟨r, bounded_relation_complexity_of_section_coordinate⟩ : ∃ r : HomogeneousBinaryMap E d, r.arithmeticAction_1 = g.arithmeticAction_1 := ⟨⟨h_loc_16503 0, h_loc_16503 1, g.hom 0, g.hom 1, fun v wed_100 => by
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact wed_100 (g.eq_zero_of_residue_pairings v (Fin.forall_fin_two.2 h))⟩, funext fun v => funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)⟩
  have fin : {x | binary_map_point_condition r x}.Finite := by
    by_contra inf
    obtain ⟨T, a, b⟩ := Set.Infinite.exists_subset_card_eq inf (B * finrank ℚ E ^ k + 1)
    have := pp E r T fun x hx => a hx
    omega
  refine ⟨insert ![1, 0] (fin.toFinset.image fun x => ![τ (derivation_embedding_entry_1 x 1), -τ (derivation_embedding_entry_1 x 0)]),
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans
      (pp E r _ fun x hx => fin.mem_toFinset.1 hx))), fun c hc => ?_, fun s hs ⟨G, e, k, hG, period_function_space, mono, z⟩ => ?_⟩
  · rcases Finset.mem_insert.1 hc with rfl | hc
    · simp
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hc
      cases x <;> simp [derivation_embedding_entry_1]
  choose s₀ e1 using hs
  obtain rfl : τ ∘ s₀ = s := funext e1
  rcases eq_or_ne s₀ 0 with rfl | s0
  · exact ⟨_, Finset.mem_insert_self _ _, by simp⟩
  obtain ⟨x, a, a0, rfl⟩ := exists_scalar_multiple_of_projective_coordinate s0
  refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (fin.mem_toFinset.2 (?_ : binary_map_point_condition r x))), by
    simp [Fin.sum_univ_two]; ring⟩
  choose p c c0 hp using fun n => exists_scalar_multiple_of_projective_coordinate ((g.iterated_finite_family_bound n).arithmetic_action_ne_zero (right_ne_zero_of_smul s0))
  obtain ⟨i, j, lt, q⟩ := (finite_projective_zero_set τ hG period_function_space).exists_lt_map_eq_of_forall_mem (f := fun i => p (k i)) fun i => by
    have := (congrArg (fun v : Fin 2 → base_field => eval v G) ((iterate_action_map g τ (k i) (a • derivation_embedding_entry_1 x)).trans
      ((congrArg (τ ∘ ·) ((g.arithmetic_action_iterate _ _).symm.trans (((g.iterated_finite_family_bound _).matrix_action_smul _ _).trans
        ((congrArg _ (hp _)).trans (smul_smul _ _ _))))).trans (map_comp_smul_1 τ _ _)))).symm.trans (z i)
    exact (mul_eq_zero.1 ((eval_smul_of_homogeneous hG _ _).symm.trans this)).resolve_left
      (pow_ne_zero _ ((map_ne_zero τ).2 (mul_ne_zero (pow_ne_zero _ a0) (c0 _))))
  refine ⟨k i, k j, mono lt, c (k j) / c (k i), div_ne_zero (c0 _) (c0 _), ?_⟩
  have w : ∀ n, r.arithmeticAction_1^[n] (derivation_embedding_entry_1 x) = c n • derivation_embedding_entry_1 (p n) := fun n => by
    rw [bounded_relation_complexity_of_section_coordinate]; exact (g.arithmetic_action_iterate _ _).symm.trans (hp n)
  rw [w, w, show p (k i) = p (k j) from q, smul_smul, div_mul_cancel₀ _ (c0 _)]

theorem lie_comparison_vanishing_bound {δ m N b l : ℕ} (F : DifferentialLieComparison L 2 δ) {ι : Fin 3 → GeneratedDegreeBound L 1} (hι : ∀ i, (ι i).IsHomogeneous m)
    {Y : Set (finite_coordinate_space L 1)} (gen : GeneralPosition_1 N Y) (analytic_at_of_local_condition : 0 < l)
    (pre : ∀ t ∈ Y, field_range_le_of_ratios_generate ι t ≠ 0 ∧ ∃ (a p : ℕ) (c : L), 0 < p ∧ F.arithmeticAction_1^[a + p] (field_range_le_of_ratios_generate ι t) = c • F.arithmeticAction_1^[a] (field_range_le_of_ratios_generate ι t))
    {R : Finset I} {P : I → MvPolynomial polynomial_jacobian_condition_1 L} (hP : ∀ i ∈ R, ∃ e : ℕ × ℕ, e.1 ≤ b ∧ bidegree_condition_3 (P i) e)
    {ψ : (Fin 2 → L) → Fin 2 → L} (fwd : ∀ y s, satisfies_polynomial_system_1 R P y s → satisfies_polynomial_system_1 R P (F.arithmeticAction_1^[l] y) (ψ s))
    (base : ∀ y s, (∀ s, satisfies_polynomial_system_1 R P (F.arithmeticAction_1^[l] y) s) → satisfies_polynomial_system_1 R P y s) {A : Fin 2 → MvPolynomial polynomial_jacobian_condition_1 L} {e : ℕ × ℕ}
    (hA : ∀ i, bidegree_condition_3 (A i) e) {T : Finset (Fin 2 → L)} (adjoint_relation_of_local_coordinates : ∀ c ∈ T, c ≠ 0)
    (hT : ∀ t ∈ Y, (satisfies_polynomial_system_1 R P (field_range_le_of_ratios_generate ι t) fun i => eval (Sum.elim (field_range_le_of_ratios_generate ι t) t) (A i)) ∧
      ((plane_map_condition ψ fun i => eval (Sum.elim (field_range_le_of_ratios_generate ι t) t) (A i)) → ∃ c ∈ T, ∑ i, c i * eval (Sum.elim (field_range_le_of_ratios_generate ι t) t) (A i) = 0))
    (exi_138 : b * m + T.card * (e.1 * m + e.2) ≤ N) : (∀ t s, satisfies_polynomial_system_1 R P (field_range_le_of_ratios_generate ι t) s) ∨
      ∃ c : Fin 2 → L, c ≠ 0 ∧ ∀ t : Fin 2 → L, ∑ i, c i * eval (Sum.elim (field_range_le_of_ratios_generate ι t) t) (A i) = 0 := by
  by_contra h
  simp only [satisfies_polynomial_system_1] at h
  push Not at h
  obtain ⟨⟨t₀, s₀, i₀, r₀, n₀⟩, h⟩ := h
  obtain ⟨e₀, le, h₀⟩ := hP i₀ r₀
  obtain ⟨G, hG, a1⟩ : ∃ G : EmbeddingParameters L 1, G.IsHomogeneous (e₀.1 * m + e₀.2 * 0) ∧
      ∀ t, eval t G = eval (Sum.elim (field_range_le_of_ratios_generate ι t) s₀) (P i₀) :=
    ⟨_, h₀.is_homogeneous_bind_bihomogeneous hι fun i => isHomogeneous_C _ (s₀ i), fun t => by simp only [eval_bind_sum_elim, eval_C]; rfl⟩
  obtain ⟨H, hH, a2⟩ : ∃ H : (Fin 2 → L) → EmbeddingParameters L 1, (∀ c, (H c).IsHomogeneous (e.1 * m + e.2 * 1)) ∧
      ∀ t c, eval t (H c) = ∑ i, c i * eval (Sum.elim (field_range_le_of_ratios_generate ι t) t) (A i) :=
    ⟨fun c => ∑ i, C (c i) * bind₁ (Sum.elim ι X) (A i), fun c => IsHomogeneous.sum _ _ _ fun i _ =>
      ((hA i).is_homogeneous_bind_bihomogeneous hι (isHomogeneous_X L)).C_mul _, fun t c => by
        simp only [map_sum, map_mul, eval_C]
        exact Finset.sum_congr rfl fun i _ => congrArg _ ((eval_bind_sum_elim ι _ _ t).trans
          (congrArg (fun s : Fin 2 → L => eval (Sum.elim (field_range_le_of_ratios_generate ι t) s) (A i)) (funext fun _ => eval_X _)))⟩
  refine mul_ne_zero (fun z => n₀ (by rw [← a1, z, map_zero])) (Finset.prod_ne_zero_iff.2 fun c hc z =>
    (h c (adjoint_relation_of_local_coordinates c hc)).elim fun t q => q (by rw [← a2, z, map_zero])) (general_position_iff.1 gen (G * ∏ c ∈ T, H c) _
      (hG.mul (IsHomogeneous.prod T H _ fun c _ => hH c)) ?_ fun t ht => ?_)
  · rw [Finset.sum_const, smul_eq_mul, mul_zero, add_zero, mul_one]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _).trans exi_138
  rw [map_mul, a1, map_prod, mul_eq_zero, or_iff_not_imp_left]
  intro nb
  refine ((hT t ht).2 ?_).elim fun c z => Finset.prod_eq_zero z.1 ((a2 _ _).trans z.2)
  obtain ⟨frame_residual, a, p, c, p0, eve_101⟩ := pre t ht
  have on := (hT t ht).1
  generalize (fun i => eval (Sum.elim (field_range_le_of_ratios_generate ι t) t) (A i)) = s at on ⊢
  generalize field_range_le_of_ratios_generate ι t = y at on frame_residual eve_101 nb
  have f1 : ∀ k, satisfies_polynomial_system_1 R P (F.arithmeticAction_1^[l * k] y) (ψ^[k] s) := fun k => by
    induction k with
    | zero => exact on
    | succ k ih =>
      rw [Function.iterate_succ_apply', mul_add_one, add_comm, Function.iterate_add_apply]
      exact fwd _ _ ih
  have f2 : ∀ k, ¬ ∀ s, satisfies_polynomial_system_1 R P (F.arithmeticAction_1^[l * k] y) s := fun k => by
    induction k with
    | zero => exact fun q => nb (q s₀ i₀ r₀)
    | succ k ih =>
      rw [mul_add_one, add_comm, Function.iterate_add_apply]
      exact fun q => ih fun s => base _ s q
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left a analytic_at_of_local_condition)
  have map_ring_bifiltration_exp_mul_exp := f2 a
  simp only [satisfies_polynomial_system_1, hi] at map_ring_bifiltration_exp_mul_exp
  push Not at map_ring_bifiltration_exp_mul_exp
  obtain ⟨s₁, i₁, r₁, n₁⟩ := map_ring_bifiltration_exp_mul_exp
  obtain ⟨e₁, -, h₁⟩ := hP i₁ r₁
  have a3 : ∀ s : Fin 2 → L, eval s (bind₁ (Sum.elim (fun j => C (F.arithmeticAction_1^[a + i] y j)) X) (P i₁)) =
      eval (Sum.elim (F.arithmeticAction_1^[a + i] y) s) (P i₁) := fun s => (eval_bind_sum_elim _ _ _ s).trans
    (congrArg₂ (fun (u : Fin 3 → L) (v : Fin 2 → L) => eval (Sum.elim u v) (P i₁)) (funext fun _ => eval_C _)
      (funext fun _ => eval_X _))
  refine ⟨_, _, fun k => a + k * p, h₁.is_homogeneous_bind_bihomogeneous (fun j => isHomogeneous_C _ (F.arithmeticAction_1^[a + i] y j)) (isHomogeneous_X L),
    fun z => n₁ ((a3 _).symm.trans (by rw [z, map_zero])),
    fun _ _ lt => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right lt p0) _, fun k => (a3 _).trans ?_⟩
  obtain ⟨c', q⟩ := iterate_period_add_mul_eq_smul F eve_101 i (l * k)
  have w := f1 (a + k * p) i₁ r₁
  rw [mul_add, hi, ← mul_assoc, q] at w
  exact (mul_eq_zero.1 ((h₁.smul _ _ _).symm.trans w)).resolve_left (pow_ne_zero _ (left_ne_zero_of_smul
    (((F.arithmetic_action_iterate _ _).symm.trans_ne ((F.iterated_finite_family_bound _).arithmetic_action_ne_zero frame_residual)) ∘ q.trans)))

end
end AlgebraicCoordinates_1.admissible_local_sections
