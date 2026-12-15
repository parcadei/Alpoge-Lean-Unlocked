module

public import P.VariableConditionExtend_M12880
public import P.WeightlessPointMassTransfer_M89696

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.PeriodMatrix

variable {A B N N' M Q ι κ : Type} [Fintype A] [Fintype B] [Fintype N] [Fintype N'] [Fintype M] [Fintype Q]
  [Fintype ι] [Fintype κ]

def extend_index_unit (φ : B × N → A × N') (β : B × N) : A × N' × Unit := ((φ β).1, (φ β).2, ())

def exists_coprime_singular_locus_bound (N' M : Type) [Fintype N'] [Fintype M] (q : Q → double_block_equiv) (δ : ℝ) : Moc_101 (N' × Unit) :=
  (Moc_101.finite_family_of_curried_bounds N').mul (block_valuation_transfer_1 M q δ)

def field_coordinate_relations (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → double_block_equiv) (δ : ℝ) (e' : Moc_101 B) (e : Moc_101 A) : Prop :=
  (push (e'.mul (Moc_101.finite_family_of_curried_bounds N)) (extend_index_unit φ)).labelled_configuration_relation (e.mul (exists_coprime_singular_locus_bound N' M q δ))

omit [Fintype A] [Fintype B] [Fintype N] [Fintype N'] in
theorem injective_matrix_index_of_injective {φ : B × N → A × N'} (hφ : Function.Injective φ) : Function.Injective (extend_index_unit φ) :=
  fun _ _ h => hφ (Prod.ext (congrArg (·.1) h) (congrArg (·.2.1) h))

omit [Fintype A] [Fintype B] in
theorem weightless_point_mass_transfer_1 {φ : B × N → A × N'} (hφ : Function.Injective φ) (c : B × N → M) (q : Q → double_block_equiv) {δ : ℝ}
    {e' : Moc_101 B} {e : Moc_101 A} {ψ' ψ} (lie_bracket_eq_zero_of_ne : WeightlessPointMass e' ψ') (he : WeightlessPointMass e ψ)
    (h_loc_976 : ∀ α α', (∀ l, e.d l = 0 → ψ α l = ψ α' l) → α = α')
    (outside_exceptional_primes : ∀ l, e'.d l = 0 ∨ (∃ p, q p = e'.d l) ∧ ∀ β β', c β = c β' →
      (∀ l', e.d l' = e'.d l → ψ (φ β).1 l' = ψ (φ β').1 l') → ψ' β.1 l = ψ' β'.1 l)
    (hw : e'.wei_121 ≤ e.wei_121 + δ) : field_coordinate_relations φ M q δ e' e := by
  classical
  let χ : B × N → ∀ l, (e.mul (exists_coprime_singular_locus_bound N' M q δ)).X l := fun β =>
    Sum.rec (ψ (φ β).1) (Sum.rec (fun _ => (φ β).2) fun _ => c β)
  have h_loc_3727 : ∀ β β', (∀ l, (e.mul (exists_coprime_singular_locus_bound N' M q δ)).d l = 0 → χ β l = χ β' l) → β = β' := fun β β' h =>
    hφ (Prod.ext (h_loc_976 _ _ fun l hl => h (.inl l) hl) (h (.inr (.inl ())) rfl))
  refine transfer_of_unit_evaluation (injective_matrix_index_of_injective hφ) (lie_bracket_eq_zero_of_ne.mul (WeightlessPointMass.finite_family_of_curried_bounds N)) χ ?_ (fun β => ?_) (fun α x β h h₀ => ⟨β, ?_⟩)
    ?_ ?_ ?_
  · rintro (l | l | l) x
    exacts [he.wt l x, rfl, rfl]
  · have h₃ : (block_valuation_transfer_1 M q δ).T () (fun _ => c β) = 1 := ite_eq_left fun _ _ => rfl
    exact (congrArg₂ (· * ·) (he.one _)
      ((congrArg₂ (· * ·) ((WeightlessPointMass.finite_family_of_curried_bounds N').one (φ β).2) h₃).trans (mul_one 1))).trans (mul_one 1)
  · obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
    obtain ⟨h₂, h₃⟩ := mul_ne_zero_iff.1 h₂
    have h₁ := he.eq_of_point_mass_ne_zero_1 h₁
    have h₂ := (WeightlessPointMass.finite_family_of_curried_bounds N').eq_of_point_mass_ne_zero_1 h₂
    have h₃ : ∀ u v, x (.inr (.inr u)) = x (.inr (.inr v)) := by_contra fun H => h₃ (ite_eq_right H)
    have hα : α.1 = (φ β).1 := h_loc_976 _ _ fun l hl => (congrFun h₁ l).symm.trans (h₀ (.inl l) hl)
    refine ⟨Prod.ext hα (Prod.ext ((congrFun h₂ ()).symm.trans (h₀ (.inr (.inl ())) rfl)) rfl), funext ?_⟩
    rintro (l | l | l)
    · exact (congrFun h₁ l).trans (by rw [hα])
    · exact h₀ _ rfl
    · exact (h₃ l none).trans (h₀ (.inr (.inr none)) rfl)
  · rintro (l | l)
    · exact (outside_exceptional_primes l).imp_right fun h => ⟨.inr (.inr (some _)), h.1.choose_spec⟩
    · exact .inl rfl
  · rintro (l | l) β β' h
    · rcases outside_exceptional_primes l with h₀ | ⟨⟨p, hp⟩, h₀⟩
      · rw [h_loc_3727 β β' fun l' hl' => h l' (hl'.trans h₀.symm)]
      · exact h₀ β β' (h (.inr (.inr (some p))) hp) fun l' hl' => h (.inl l') hl'
    · rw [h_loc_3727 β β' h]
  · change e'.wei_121 + 0 ≤ e.wei_121 + (0 + δ)
    rwa [add_zero, zero_add]

theorem finite_family_cover_eq_zero (A : Type) [Fintype A] : (Moc_101.finite_family_of_curried_bounds A).inv_product_pos_and_le_inv_mul_pow = 0 := by simp [Moc_101.inv_product_pos_and_le_inv_mul_pow, Moc_101.finite_family_of_curried_bounds]

private theorem finite_cover_bound_le {q : Q → double_block_equiv} {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (δ : ℝ) :
    (exists_coprime_singular_locus_bound N' M q δ).inv_product_pos_and_le_inv_mul_pow ≤ R := by
  rw [exists_coprime_singular_locus_bound, Moc_101.combined_cover_eq_max, finite_family_cover_eq_zero]
  exact max_le hR (Real.iSup_le (norm_block_transfer_le hR hq δ) hR)

theorem flat_comparison_of_norm_le (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N'] [Nonempty M]
    {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → double_block_equiv} {δ R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    {b' : κ → Moc_101 B} {a' : ι → Moc_101 B} {b : κ → Moc_101 A} {a : ι → Moc_101 A} (hb : ∀ k, field_coordinate_relations φ M q δ (b' k) (b k))
    (ha : ∀ i, field_coordinate_relations φ M q δ (a' i) (a i)) (rb' : ∀ k, (b' k).inv_product_pos_and_le_inv_mul_pow ≤ R) (ra' : ∀ i, (a' i).inv_product_pos_and_le_inv_mul_pow ≤ R)
    (norm_leading_coeff_mul_le : ∀ k, (b k).inv_product_pos_and_le_inv_mul_pow ≤ R) (bounded_relation_complexity_of_section_coordinate : ∀ i, (a i).inv_product_pos_and_le_inv_mul_pow ≤ R) (m : Matrix κ ι ℚ) :
    (homogeneous_zero_of_linear_tests 1 b' a' m).ex F 1 ≤ (homogeneous_zero_of_linear_tests 1 b a m).ex F 1 * Real.exp
      (Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) + 2 * δ +
        2 * Real.pi * R * Real.log (Fintype.card M) +
        7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) := by
  have up := (local_valuation_matrix_estimate F (s := 1) one_pos b' a' m (fun _ : Unit => Moc_101.finite_family_of_curried_bounds N) (fun _ : Unit => Moc_101.finite_family_of_curried_bounds N) 1
    hR rb' ra' (fun _ => (finite_family_cover_eq_zero N).trans_le hR) fun _ => (finite_family_cover_eq_zero N).trans_le hR).1
  have down := (local_valuation_matrix_estimate F (s := 1) one_pos b a m (fun _ : Unit => exists_coprime_singular_locus_bound N' M q δ)
    (fun _ : Unit => exists_coprime_singular_locus_bound N' M q δ) 1 hR norm_leading_coeff_mul_le bounded_relation_complexity_of_section_coordinate (fun _ => finite_cover_bound_le hR hq δ) fun _ => finite_cover_bound_le hR hq δ).2
  have mid := FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F (matrix_configuration_congr (s := 1) (fun k : κ × Unit => hb k.1) (fun i : ι × Unit => ha i.1)
    (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))) one_pos
  have cat : (exi_114 1 (exists_coprime_singular_locus_bound N' M q δ) (exists_coprime_singular_locus_bound N' M q δ)).ex F 1 ≤
      Real.exp ((2 * δ + 2 * Real.pi * R * Real.log (Fintype.card M)) / 1) := by
    rw [exists_coprime_singular_locus_bound, trace_factor_mul, uniform_trace_estimate_1 F zero_le_one, one_mul]
    exact block_ex_le_exp F hR hq δ one_pos
  rw [unit_trace_pairing_eq, uniform_trace_estimate_1 F zero_le_one, mul_one, homogeneous_ex_eq_exp F (injective_matrix_index_of_injective hφ)] at up
  rw [unit_trace_pairing_eq] at down
  refine up.trans ((mul_le_mul_of_nonneg_left (mid.trans (down.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left cat (FiniteVariableFamily.ex_nonneg _ _ _)) (Real.exp_pos _).le))) (Real.exp_pos _).le).trans_eq ?_)
  simp only [Fintype.card_prod, Fintype.card_unique, mul_one, one_mul, div_one, Nat.cast_mul, Real.exp_add]
  ring

def SquareCornerBounds (R : ℝ) (e' e : Moc_101 A) : Prop := ∃ f, e'.local_transfer_comparison_2 R f ∧ f.valuation_transfer_compatible e

theorem SquareCornerBounds.up {R : ℝ} {e' e : Moc_101 A} (h : SquareCornerBounds R e' e) (c : ℝ) : SquareCornerBounds R (e'.up c) (e.up c) :=
  let ⟨_, h₁, h₂⟩ := h
  ⟨_, h₁.up c, h₂.up c⟩

theorem SquareCornerBounds.mul {R : ℝ} {e' e : Moc_101 A} {f' f : Moc_101 B} (h : SquareCornerBounds R e' e) (h' : SquareCornerBounds R f' f) :
    SquareCornerBounds R (e'.mul f') (e.mul f) :=
  let ⟨_, h₁, h₂⟩ := h
  let ⟨_, h₁', h₂'⟩ := h'
  ⟨_, h₁.mul h₁', h₂.mul h₂'⟩

def local_transfer_comparison (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → double_block_equiv) (δ R : ℝ) (e' : Moc_101 B) (e : Moc_101 A) : Prop :=
  ∃ f' f, e'.labelled_configuration_relation f' ∧ field_coordinate_relations φ M q δ f' f ∧ SquareCornerBounds R f e ∧ f'.inv_product_pos_and_le_inv_mul_pow ≤ R ∧ f.inv_product_pos_and_le_inv_mul_pow ≤ R

theorem block_transfer_uniform_bound (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N'] [Nonempty M]
    {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → double_block_equiv} {δ R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    {b' : κ → Moc_101 B} {a' : ι → Moc_101 B} {b : κ → Moc_101 A} {a : ι → Moc_101 A} (hb : ∀ k, local_transfer_comparison φ M q δ R (b' k) (b k))
    (ha : ∀ i, local_transfer_comparison φ M q δ R (a' i) (a i)) (m : Matrix κ ι ℚ) {D μ : ℝ}
    (hD : Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) ≤ D)
    (hμ : Real.log (Fintype.card M) ≤ μ) :
    (homogeneous_zero_of_linear_tests 1 b' a' m).ex F 1 ≤ Real.exp (D + 2 * δ + 2 * Real.pi * R * μ +
      14 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) * (homogeneous_zero_of_linear_tests 1 b a m).ex F 1 := by
  choose b₁ b₂ hb₁ hb₂ h_mem_2249 h_arg_5675 h_arg_2773 using hb
  choose a₁ a₂ ha₁ ha₂ ha₃ h_arg_1758 h_arg_10243 using ha
  choose b₃ h_mem_2249 h_ne_zero_235 using h_mem_2249
  choose a₃ ha₃ h_loc_8915 using ha₃
  have h₁ := FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F (matrix_configuration_congr (s := 1) hb₁ ha₁ m) one_pos
  have h₂ := flat_comparison_of_norm_le F hφ hR hq hb₂ ha₂ h_arg_5675 h_arg_1758 h_arg_2773 h_arg_10243 m
  have h₃ := homogeneous_test_ex_mono F (s := 1) one_pos hR h_mem_2249 ha₃ m
  have h₄ := exponent_le_of_linear_tests F (s := 1) one_pos h_ne_zero_235 h_loc_8915 m
  refine h₁.trans (h₂.trans ((mul_le_mul_of_nonneg_right (h₃.trans (mul_le_mul_of_nonneg_right h₄
    (Real.exp_pos _).le)) (Real.exp_pos _).le).trans ?_))
  rw [mul_assoc, mul_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (FiniteVariableFamily.ex_nonneg _ _ _)
  have := mul_le_mul_of_nonneg_left hμ (by positivity : 0 ≤ 2 * Real.pi * R)
  linarith

omit [Fintype A] [Fintype B] in
theorem exists_injective_lift_of_lower_bound {m lo : ℕ} (τ : Fin m → A → B) (S : B → Finset (Fin m))
    (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x) (h : ∀ x, lo ≤ #(S x)) :
    ∃ φ : B × Fin lo → A × Fin m, Function.Injective φ ∧ ∀ β, τ (φ β).2 (φ β).1 = β.1 := by
  choose f hf using fun x => Function.Embedding.exists_of_card_le_finset ((Fintype.card_fin lo).trans_le (h x))
  choose ω hω using fun (β : B × Fin lo) => (hS _ _).1 (mem_coe.1 (hf β.1 ⟨β.2, rfl⟩))
  refine ⟨fun β => (ω β, f β.1 β.2), ?_, hω⟩
  rintro ⟨x, r⟩ ⟨x', r'⟩ H
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj H
  obtain rfl : x = x' := (hω (x, r)).symm.trans (by rw [h₁, h₂]; exact hω (x', r'))
  exact Prod.ext rfl ((f x).injective h₂)

omit [Fintype A] [Fintype B] in
theorem exists_injective_label_of_upper_bound {m hi : ℕ} (τ : Fin m → A → B) (hτ : ∀ c, Function.Injective (τ c))
    (S : B → Finset (Fin m)) (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x) (h : ∀ x, #(S x) ≤ hi) :
    ∃ φ : A × Fin m → B × Fin hi, Function.Injective φ ∧ ∀ β, (φ β).1 = τ β.2 β.1 := by
  have f : ∀ x, S x ↪ Fin hi := fun x =>
    (Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe, Fintype.card_fin] using h x)).some
  have key : ∀ x x' c c', x = x' → f x c = f x' c' → c.1 = c'.1 := by
    rintro x _ c c' rfl H
    rw [(f x).injective H]
  refine ⟨fun β => (τ β.2 β.1, f _ ⟨β.2, (hS _ _).2 ⟨β.1, rfl⟩⟩), ?_, fun _ => rfl⟩
  rintro ⟨ω, c⟩ ⟨ω', c'⟩ H
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj H
  obtain rfl : c = c' := key _ _ _ _ h₁ h₂
  exact Prod.ext (hτ c h₁) rfl

end Ari_102.FiniteConfigurations.PeriodMatrix
