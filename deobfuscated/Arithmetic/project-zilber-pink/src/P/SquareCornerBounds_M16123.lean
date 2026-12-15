module

public import P.VariableConditionExtend_M12880
public import P.WeightlessPointMassTransfer_M89696

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.PeriodMatrix

variable {A B N N' M Q ι κ : Type} [Fintype A] [Fintype B] [Fintype N] [Fintype N'] [Fintype M]
  [Fintype Q] [Fintype ι] [Fintype κ]

def extend_index_unit (φ : B × N → A × N') (β : B × N) : A × N' × Unit := ((φ β).1, (φ β).2, ())

def exists_coprime_singular_locus_bound (N' M : Type) [Fintype N'] [Fintype M] (q : Q → double_block_equiv) (δ : ℝ) : Moc_101 (N' × Unit) :=
  (Moc_101.finite_family_of_curried_bounds N').mul (block_valuation_transfer_1 M q δ)

def field_coordinate_relations (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → double_block_equiv) (δ : ℝ) (e' : Moc_101 B)
    (e : Moc_101 A) : Prop :=
  (push (e'.mul (Moc_101.finite_family_of_curried_bounds N)) (extend_index_unit φ)).labelled_configuration_relation (e.mul (exists_coprime_singular_locus_bound N' M q δ))

omit [Fintype A] [Fintype B] [Fintype N] [Fintype N'] in
theorem injective_matrix_index_of_injective {φ : B × N → A × N'} (hφ : Function.Injective φ) :
    Function.Injective (extend_index_unit φ) := by
  intro β β' h
  simp only [extend_index_unit, Prod.mk.injEq] at h
  exact hφ (Prod.ext h.1 h.2.1)

omit [Fintype A] [Fintype B] in
theorem weightless_point_mass_transfer_1 {φ : B × N → A × N'} (hφ : Function.Injective φ) (c : B × N → M) (q : Q → double_block_equiv)
    {δ : ℝ}
    {e' : Moc_101 B} {e : Moc_101 A} {ψ' ψ} (lie_bracket_eq_zero_of_ne : WeightlessPointMass e' ψ') (he : WeightlessPointMass e ψ)
    (h_loc_976 : ∀ α α', (∀ l, e.d l = 0 → ψ α l = ψ α' l) → α = α')
    (outside_exceptional_primes : ∀ l, e'.d l = 0 ∨ (∃ p, q p = e'.d l) ∧ ∀ β β', c β = c β' →
      (∀ l', e.d l' = e'.d l → ψ (φ β).1 l' = ψ (φ β').1 l') → ψ' β.1 l = ψ' β'.1 l)
    (hw : e'.wei_121 ≤ e.wei_121 + δ) : field_coordinate_relations φ M q δ e' e := by
  classical
  let χ : B × N → ∀ l, (e.mul (exists_coprime_singular_locus_bound N' M q δ)).X l :=
    fun β => Sum.rec (ψ (φ β).1) (Sum.rec (fun _ => (φ β).2) fun _ => c β)
  have h_loc_3727 : ∀ β β', (∀ l, (e.mul (exists_coprime_singular_locus_bound N' M q δ)).d l = 0 → χ β l = χ β' l) →
      β = β' :=
    fun β β' h => hφ (Prod.ext (h_loc_976 _ _ fun l hl => h (.inl l) hl) (h (.inr (.inl ())) rfl))
  refine transfer_of_unit_evaluation (injective_matrix_index_of_injective hφ) (lie_bracket_eq_zero_of_ne.mul (WeightlessPointMass.finite_family_of_curried_bounds N)) χ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (l | ⟨⟩ | o) x
    exacts [he.wt l x, rfl, rfl]
  · intro β
    simp [χ, extend_index_unit, exists_coprime_singular_locus_bound, Moc_101.mul, he.one, Moc_101.finite_family_of_curried_bounds, block_valuation_transfer_1]
  · rintro ⟨α, n', ⟨⟩⟩ x' β₀ hx h0
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 hx
    obtain ⟨h₃, h₄⟩ := mul_ne_zero_iff.1 h₂
    have hψ := he.eq_of_point_mass_ne_zero_1 h₁
    have hn := congrFun ((WeightlessPointMass.finite_family_of_curried_bounds N').eq_of_point_mass_ne_zero_1 h₃) ()
    have hu : ∀ u v : Option Q, @Eq M (x' (.inr (.inr u))) (x' (.inr (.inr v))) := by
      simpa [block_valuation_transfer_1] using h₄
    have hα : α = (φ β₀).1 :=
      h_loc_976 _ _ fun l hl => (congrFun hψ l).symm.trans (h0 (.inl l) hl)
    have hn' : n' = (φ β₀).2 := hn.symm.trans (h0 (.inr (.inl ())) rfl)
    subst hα hn'
    refine ⟨β₀, rfl, funext ?_⟩
    rintro (l | ⟨⟩ | o)
    · exact congrFun hψ l
    · exact h0 _ rfl
    · exact (hu o none).trans (h0 (.inr (.inr none)) rfl)
  · rintro (l | ⟨⟩)
    · rcases outside_exceptional_primes l with hl | ⟨⟨p, hp⟩, -⟩
      exacts [.inl hl, .inr ⟨.inr (.inr (some p)), hp⟩]
    · exact .inl rfl
  · rintro (l | ⟨⟩) β β' h
    · rcases outside_exceptional_primes l with hl | ⟨⟨p, hp⟩, hl⟩
      · obtain rfl := h_loc_3727 β β' fun l' hl' => h l' (hl'.trans hl.symm)
        rfl
      · exact hl β β' (h (.inr (.inr (some p))) hp) fun l' hl' => h (.inl l') hl'
    · obtain rfl := h_loc_3727 β β' h
      rfl
  · simpa [exists_coprime_singular_locus_bound, Moc_101.mul, Moc_101.finite_family_of_curried_bounds, block_valuation_transfer_1] using hw

theorem finite_family_cover_eq_zero (A : Type) [Fintype A] : (Moc_101.finite_family_of_curried_bounds A).inv_product_pos_and_le_inv_mul_pow = 0 := by
  simp [Moc_101.inv_product_pos_and_le_inv_mul_pow, Moc_101.finite_family_of_curried_bounds]

private theorem finite_cover_bound_le {q : Q → double_block_equiv} {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    (δ : ℝ) :
    (exists_coprime_singular_locus_bound N' M q δ).inv_product_pos_and_le_inv_mul_pow ≤ R := by
  rw [exists_coprime_singular_locus_bound, Moc_101.combined_cover_eq_max, finite_family_cover_eq_zero]
  exact max_le hR (Real.iSup_le (norm_block_transfer_le hR hq δ) hR)

theorem flat_comparison_of_norm_le (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N']
    [Nonempty M] {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → double_block_equiv} {δ R : ℝ}
    (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) {b' : κ → Moc_101 B} {a' : ι → Moc_101 B} {b : κ → Moc_101 A}
    {a : ι → Moc_101 A} (hb : ∀ k, field_coordinate_relations φ M q δ (b' k) (b k))
    (ha : ∀ i, field_coordinate_relations φ M q δ (a' i) (a i)) (rb' : ∀ k, (b' k).inv_product_pos_and_le_inv_mul_pow ≤ R)
    (ra' : ∀ i, (a' i).inv_product_pos_and_le_inv_mul_pow ≤ R)
    (norm_leading_coeff_mul_le : ∀ k, (b k).inv_product_pos_and_le_inv_mul_pow ≤ R) (bounded_relation_complexity_of_section_coordinate : ∀ i, (a i).inv_product_pos_and_le_inv_mul_pow ≤ R) (m : Matrix κ ι ℚ) :
    (homogeneous_zero_of_linear_tests 1 b' a' m).ex F 1 ≤ (homogeneous_zero_of_linear_tests 1 b a m).ex F 1 * Real.exp
      (Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) +
        2 * δ +
        2 * Real.pi * R * Real.log (Fintype.card M) +
        7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) := by
  classical
  have hN : ∀ _ : Unit, (Moc_101.finite_family_of_curried_bounds N).inv_product_pos_and_le_inv_mul_pow ≤ R := fun _ => (finite_family_cover_eq_zero N).trans_le hR
  have hP : ∀ _ : Unit, (exists_coprime_singular_locus_bound N' M q δ).inv_product_pos_and_le_inv_mul_pow ≤ R := fun _ => finite_cover_bound_le hR hq δ
  have hp : (homogeneous_zero_of_linear_tests 1 (fun _ : Unit => exists_coprime_singular_locus_bound N' M q δ) (fun _ : Unit => exists_coprime_singular_locus_bound N' M q δ)
      1).ex F 1 ≤
      Real.exp (2 * δ + 2 * Real.pi * R * Real.log (Fintype.card M)) := by
    rw [unit_trace_pairing_eq, exists_coprime_singular_locus_bound, trace_factor_mul, uniform_trace_estimate_1 F zero_le_one, one_mul]
    exact (block_ex_le_exp F (s := 1) (M := M) hR hq δ one_pos).trans_eq (by simp)
  obtain ⟨h1, -⟩ := local_valuation_matrix_estimate F one_pos b' a' m (fun _ : Unit => Moc_101.finite_family_of_curried_bounds N)
    (fun _ : Unit => Moc_101.finite_family_of_curried_bounds N) 1 hR rb' ra' hN hN
  obtain ⟨-, h2⟩ := local_valuation_matrix_estimate F one_pos b a m (fun _ : Unit => exists_coprime_singular_locus_bound N' M q δ)
    (fun _ : Unit => exists_coprime_singular_locus_bound N' M q δ) 1 hR norm_leading_coeff_mul_le bounded_relation_complexity_of_section_coordinate hP hP
  rw [unit_trace_pairing_eq, uniform_trace_estimate_1 F zero_le_one, mul_one,
    homogeneous_ex_eq_exp F (injective_matrix_index_of_injective hφ)] at h1
  have h3 := FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F (matrix_configuration_congr (s := 1) (fun k : κ × Unit => hb k.1)
    (fun i : ι × Unit => ha i.1) (Matrix.kroneckerMap (· * ·) m 1)) one_pos
  refine (h1.trans (mul_le_mul_of_nonneg_left (h3.trans (h2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (FiniteVariableFamily.ex_nonneg F 1 _)) (Real.exp_pos _).le)))
    (Real.exp_pos _).le)).trans_eq ?_
  simp [Real.exp_add]
  ring

def SquareCornerBounds (R : ℝ) (e' e : Moc_101 A) : Prop := ∃ f, e'.local_transfer_comparison_2 R f ∧ f.valuation_transfer_compatible e

theorem SquareCornerBounds.up {R : ℝ} {e' e : Moc_101 A} (h : SquareCornerBounds R e' e) (c : ℝ) :
    SquareCornerBounds R (e'.up c) (e.up c) :=
  let ⟨f, h₁, h₂⟩ := h
  ⟨f.up c, h₁.up c, h₂.up c⟩

theorem SquareCornerBounds.mul {R : ℝ} {e' e : Moc_101 A} {f' f : Moc_101 B} (h : SquareCornerBounds R e' e) (h' : SquareCornerBounds R f' f) :
    SquareCornerBounds R (e'.mul f') (e.mul f) :=
  let ⟨g, h₁, h₂⟩ := h
  let ⟨g', h₁', h₂'⟩ := h'
  ⟨g.mul g', h₁.mul h₁', h₂.mul h₂'⟩

def local_transfer_comparison (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → double_block_equiv) (δ R : ℝ) (e' : Moc_101 B)
    (e : Moc_101 A) : Prop :=
  ∃ f' f, e'.labelled_configuration_relation f' ∧ field_coordinate_relations φ M q δ f' f ∧ SquareCornerBounds R f e ∧ f'.inv_product_pos_and_le_inv_mul_pow ≤ R ∧ f.inv_product_pos_and_le_inv_mul_pow ≤ R

theorem block_transfer_uniform_bound (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N']
    [Nonempty M] {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → double_block_equiv} {δ R : ℝ}
    (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) {b' : κ → Moc_101 B} {a' : ι → Moc_101 B} {b : κ → Moc_101 A}
    {a : ι → Moc_101 A} (hb : ∀ k, local_transfer_comparison φ M q δ R (b' k) (b k))
    (ha : ∀ i, local_transfer_comparison φ M q δ R (a' i) (a i)) (m : Matrix κ ι ℚ) {D μ : ℝ}
    (hD : Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) ≤
      D)
    (hμ : Real.log (Fintype.card M) ≤ μ) :
    (homogeneous_zero_of_linear_tests 1 b' a' m).ex F 1 ≤ Real.exp (D + 2 * δ + 2 * Real.pi * R * μ +
      14 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) *
        (homogeneous_zero_of_linear_tests 1 b a m).ex F 1 := by
  choose h_loc_14024 fb hb1 hb2 h_mem_2364 h_loc_15306 h_le_8493 using hb
  choose fa' fa harnack_imaginary_part polynomial_differentiation analytic_germ_condition_holds ha4 h_le_7462 using ha
  choose gb h_loc_13604 h_le_5509 using h_mem_2364
  choose ga h_loc_15258 h_le_5614 using analytic_germ_condition_holds
  have e1 := FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F (matrix_configuration_congr (s := 1) hb1 harnack_imaginary_part m) one_pos
  have e2 := flat_comparison_of_norm_le F hφ hR hq hb2 polynomial_differentiation h_loc_15306 ha4 h_le_8493 h_le_7462 m
  have spe_100 := homogeneous_test_ex_mono F (s := 1) one_pos hR h_loc_13604 h_loc_15258 m
  have finite_prime_condition_of_max_valuation_diff := exponent_le_of_linear_tests F (s := 1) one_pos h_le_5509 h_le_5614 m
  refine (e1.trans (e2.trans (mul_le_mul_of_nonneg_right (spe_100.trans
    (mul_le_mul_of_nonneg_right finite_prime_condition_of_max_valuation_diff (Real.exp_pos _).le)) (Real.exp_pos _).le))).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (FiniteVariableFamily.ex_nonneg F 1 _)).trans_eq
    (mul_comm _ _)
  linarith [mul_le_mul_of_nonneg_left hμ (mul_nonneg Real.two_pi_pos.le hR)]

omit [Fintype A] [Fintype B] in
theorem exists_injective_lift_of_lower_bound {m lo : ℕ} (τ : Fin m → A → B) (S : B → Finset (Fin m))
    (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x) (h : ∀ x, lo ≤ #(S x)) :
    ∃ φ : B × Fin lo → A × Fin m, Function.Injective φ ∧
      ∀ β, τ (φ β).2 (φ β).1 = β.1 := by
  classical
  choose g hg using fun x => Function.Embedding.exists_of_card_le_finset (α := Fin lo) (s := S x)
    (by simpa using h x)
  choose ω hω using fun x i => (hS x (g x i)).1 (hg x ⟨i, rfl⟩)
  refine ⟨fun β => (ω β.1 β.2, g β.1 β.2), ?_, fun β => hω β.1 β.2⟩
  rintro ⟨x, i⟩ ⟨x', i'⟩ hβ
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hβ
  obtain rfl : x = x' := by rw [← hω x i, ← hω x' i', h₁, h₂]
  exact Prod.ext rfl ((g x).injective h₂)

omit [Fintype A] [Fintype B] in
theorem exists_injective_label_of_upper_bound {m hi : ℕ} (τ : Fin m → A → B)
    (hτ : ∀ c, Function.Injective (τ c))
    (S : B → Finset (Fin m)) (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x)
    (h : ∀ x, #(S x) ≤ hi) :
    ∃ φ : A × Fin m → B × Fin hi, Function.Injective φ ∧
      ∀ β, (φ β).1 = τ β.2 β.1 := by
  classical
  have em : ∀ x, {c // c ∈ S x} ↪ Fin hi := fun x =>
    (Function.Embedding.nonempty_of_card_le (by simpa using h x)).some
  refine ⟨fun β => (τ β.2 β.1, em (τ β.2 β.1) ⟨β.2, (hS _ _).2 ⟨β.1, rfl⟩⟩), ?_,
    fun _ => rfl⟩
  have key : ∀ x y (_ : x = y) (u : {c // c ∈ S x}) (v : {c // c ∈ S y}), em x u = em y v →
      (u : Fin m) = v := by
    rintro x _ rfl u v huv
    exact congrArg Subtype.val ((em x).injective huv)
  rintro ⟨ω, c⟩ ⟨ω', c'⟩ hβ
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hβ
  obtain rfl : c = c' := key _ _ h₁ _ _ h₂
  exact Prod.ext (hτ c h₁) rfl

end Ari_102.FiniteConfigurations.PeriodMatrix
