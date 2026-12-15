module
public import P.Jump_M35996
public import P.PolynomialBoundSpec_M16620
public import P.HeightAlgebraMap_M65979
public import P.BoundedIntegralPolynomialData_M73293

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open NumberField IsDedekindDomain Module Polynomial AbcStatement_1 w_arith.V.EffectiveForm_1

def rational_parameter_condition (g : ℕ) (q : ℚ) : Prop := q.num.natAbs ≤ g ∧ q.den ≤ g

def genus_polynomial_condition_1 (g : ℕ) (f : ℤ[X]) : Prop := f.natDegree ≤ g ∧ ∀ i, |f.coeff i| ≤ (g : ℤ)

def genus_field_condition (g : ℕ) (F : Type) [Field F] [NumberField F] : Prop :=
  finrank ℚ F ≤ g ∧ (discr F).natAbs ≤ g

def distance_condition {α : Type} [PseudoMetricSpace α] (g : ℕ) (p q : α) : Prop :=
  ∃ t : ℚ, rational_parameter_condition g t ∧ dist p q = t

section Field

variable {F : Type} [Field F] [NumberField F]

def polynomial_growth_in_rational_combinations (g : ℕ) (P : F[X]) : Prop := P.natDegree ≤ g ∧ ∀ k, ht (P.coeff k) ≤ g

def genus_condition (g : ℕ) (P : MvPolynomial (Fin 2) F) : Prop :=
  P.totalDegree ≤ g ∧ ∀ m, ht (P.coeff m) ≤ g

def polynomial_value_height_1 (P : F[X]) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F x ∨ v.valuation F (P.eval x) < 1),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def finite_set_proximity (R : Finset F) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
      (_ : 1 < v.valuation F x ∨ ∃ ρ ∈ R, v.valuation F (x - ρ) < 1),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

theorem polynomial_growth_in_rational_combinations.mono {g g' : ℕ} {P : F[X]} (h : polynomial_growth_in_rational_combinations g P) (hg : g ≤ g') :
    polynomial_growth_in_rational_combinations g' P :=
  ⟨h.1.trans hg, fun k => (h.2 k).trans (by exact_mod_cast hg)⟩

theorem genus_condition.mono {g g' : ℕ} {P : MvPolynomial (Fin 2) F} (h : genus_condition g P)
    (hg : g ≤ g') : genus_condition g' P :=
  ⟨h.1.trans hg, fun k => (h.2 k).trans (by exact_mod_cast hg)⟩

theorem genus_field_condition.mono {g g' : ℕ} (h : genus_field_condition g F) (hg : g ≤ g') : genus_field_condition g' F :=
  ⟨h.1.trans hg, h.2.trans hg⟩

end Field

theorem genus_polynomial_condition_1.mono {g g' : ℕ} {f : ℤ[X]} (h : genus_polynomial_condition_1 g f) (hg : g ≤ g') :
    genus_polynomial_condition_1 g' f :=
  ⟨h.1.trans hg, fun k => (h.2 k).trans (by exact_mod_cast hg)⟩

namespace rational_parameter_condition

variable {g g' : ℕ} {a b : ℚ}

theorem mono (h : rational_parameter_condition g a) (hg : g ≤ g') : rational_parameter_condition g' a := ⟨h.1.trans hg, h.2.trans hg⟩

theorem rational_parameter_iff_height_le : rational_parameter_condition g a ↔ Height.mulHeight₁ a ≤ g := by
  rw [Rat.mulHeight₁_eq_max, Nat.cast_le, max_le_iff, rational_parameter_condition]

theorem one_le_log_norm_discr_sum (h : rational_parameter_condition g a) : 1 ≤ g := a.den_pos.trans_le h.2

theorem mul (ha : rational_parameter_condition g a) (hb : rational_parameter_condition g' b) : rational_parameter_condition (g * g') (a * b) := by
  rw [rational_parameter_iff_height_le] at *
  refine (Height.mulHeight₁_mul_le a b).trans ?_
  push_cast
  exact mul_le_mul ha hb (Height.mulHeight₁_nonneg b) (Nat.cast_nonneg _)

theorem add (ha : rational_parameter_condition g a) (hb : rational_parameter_condition g' b) : rational_parameter_condition (2 * g * g') (a + b) := by
  rw [rational_parameter_iff_height_le] at *
  refine (Height.mulHeight₁_add_le a b).trans ?_
  rw [NumberField.totalWeight_eq_finrank, finrank_self, pow_one]
  push_cast
  gcongr

theorem exi_106 (ha : rational_parameter_condition g a) : rational_parameter_condition g (-a) := by
  rwa [rational_parameter_iff_height_le, Height.mulHeight₁_neg, ← rational_parameter_iff_height_le]

theorem fg_adjoin_and_is_transcendence_basis (ha : rational_parameter_condition g a) (hb : rational_parameter_condition g' b) : rational_parameter_condition (2 * g * g') (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.exi_106

theorem exi_104 (ha : rational_parameter_condition g a) : rational_parameter_condition g a⁻¹ := by
  rwa [rational_parameter_iff_height_le, Height.mulHeight₁_inv, ← rational_parameter_iff_height_le]

theorem hol_100 (ha : rational_parameter_condition g a) (hb : rational_parameter_condition g' b) : rational_parameter_condition (g * g') (a / b) := by
  rw [div_eq_mul_inv]
  exact ha.mul hb.exi_104

theorem pow (ha : rational_parameter_condition g a) (k : ℕ) : rational_parameter_condition (g ^ k) (a ^ k) := by
  rw [rational_parameter_iff_height_le] at *
  rw [Height.mulHeight₁_pow]
  push_cast
  exact pow_le_pow_left₀ (Height.mulHeight₁_nonneg a) ha k

theorem valuation_le_of_sq_le (ha : rational_parameter_condition g (a ^ 2)) : rational_parameter_condition g a := by
  rw [rational_parameter_iff_height_le] at *
  rw [Height.mulHeight₁_pow] at ha
  nlinarith [Height.one_le_mulHeight₁ a]

theorem natCast (n : ℕ) : rational_parameter_condition (n + 1) (n : ℚ) := by
  simp [rational_parameter_condition]

end rational_parameter_condition

theorem distance_condition.mono {α : Type} [PseudoMetricSpace α] {g g' : ℕ} {p q : α}
    (h : distance_condition g p q) (hg : g ≤ g') : distance_condition g' p q :=
  h.imp fun _ ht => ⟨ht.1.mono hg, ht.2⟩

theorem distance_condition.symm {α : Type} [PseudoMetricSpace α] {g : ℕ} {p q : α}
    (h : distance_condition g p q) : distance_condition g q p :=
  h.imp fun _ ht => ⟨ht.1, by rw [dist_comm, ht.2]⟩

def specialize_arithmetic_bound (A : ℕ → ℕ → ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  (b + 2) ^ (b + 2) + (b + 1) * ∑ e ∈ Finset.range (b + 1), ∑ H ∈ Finset.range (b + 1),
    ∑ d ∈ Finset.range (b + 1), ∑ n ∈ Finset.range (b + 1), A e H d n

def unimodular_lift_bound_2 (G : ℕ → ℕ) (k : ℕ) : ℕ → ℕ := G^[99 ^ k]

theorem specialized_bound_prime_power_window (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Num_100 (specialize_arithmetic_bound A) := by
  refine ⟨fun b b' h => ?_, fun b => Nat.le_add_right _ _⟩
  have hr : Finset.range (b + 1) ⊆ Finset.range (b' + 1) := Finset.range_mono (by omega)
  have key {u u' : ℕ → ℕ} (hu : ∀ i, u i ≤ u' i) :
      ∑ i ∈ Finset.range (b + 1), u i ≤ ∑ i ∈ Finset.range (b' + 1), u' i :=
    (Finset.sum_le_sum fun i _ => hu i).trans (Finset.sum_le_sum_of_subset hr)
  refine Nat.add_le_add ?_ (Nat.mul_le_mul (by omega)
    (key fun _ => key fun _ => key fun _ => key fun _ => le_rfl))
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem mul_le_specialize_arithmetic_bound (A : ℕ → ℕ → ℕ → ℕ → ℕ) {b e H d n : ℕ} (he : e ≤ b) (hH : H ≤ b)
    (hd : d ≤ b) (hn : n ≤ b) : (b + 1) * A e H d n ≤ specialize_arithmetic_bound A b := by
  have key (u : ℕ → ℕ) {i : ℕ} (hi : i ≤ b) : u i ≤ ∑ j ∈ Finset.range (b + 1), u j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  refine le_trans (Nat.mul_le_mul_left _ ?_) (Nat.le_add_left _ _)
  exact ((key (A e H d) hn).trans (key (fun d => ∑ n ∈ _, A e H d n) hd)).trans
    ((key (fun H => ∑ d ∈ _, ∑ n ∈ _, A e H d n) hH).trans
      (key (fun e => ∑ H ∈ _, ∑ d ∈ _, ∑ n ∈ _, A e H d n) he))

theorem neg_le_specialized_bound (A : ℕ → ℕ → ℕ → ℕ → ℕ) {b e H d n : ℕ} (he : e ≤ b) (hH : H ≤ b)
    (hd : d ≤ b) (hn : n ≤ b) : A e H d n ≤ specialize_arithmetic_bound A b :=
  le_trans (Nat.le_mul_of_pos_left _ b.succ_pos) (mul_le_specialize_arithmetic_bound A he hH hd hn)

def uniform_arithmetic_growth_condition (G : ℕ → ℕ) : Prop :=
  ∀ (g d : ℕ) (f : ℤ[X]), d ≤ g → genus_polynomial_condition_1 g f → (f.map (Int.castRingHom ℚ)).Separable →
    discriminant_error_bound (f.map (Int.castRingHom ℚ)) d (1 / ((g : ℝ) + 1)) fun L => L / d + (G g : ℝ)

def field_solution_bound (F : Type) [Field F] [NumberField F] (G : ℕ → ℕ) (g₀ : ℕ) : Prop :=
  ∀ (g : ℕ) (f : ℤ[X]), g₀ ≤ g → genus_polynomial_condition_1 g f → (f.map (Int.castRingHom ℚ)).Separable →
    rat_polynomial_number_field_condition F (f.map (Int.castRingHom ℚ)) (1 / ((g : ℝ) + 1)) (G g)

def extension_growth_bound_2 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (f : ℤ[X]), genus_polynomial_condition_1 g f → (f.map (Int.castRingHom ℚ)).Separable →
    ∀ a b : ℤ, IsCoprime a b → b * differential_exactness f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((g : ℝ) + 1)) ≤
        (G g : ℝ) * (naturalRadical_1 (b * differential_exactness f a b).natAbs : ℝ)

variable {G : ℕ → ℕ}

theorem integer_bound_of_specialize_le {C : ℕ → ℕ → ℕ → ℕ → ℕ} (h : polynomial_bound_spec_4 C)
    (hG : ∀ b, specialize_arithmetic_bound C b ≤ G b) : uniform_arithmetic_growth_condition G := by
  intro g d f hd hf hs F _ _ hF x hx
  have := (neg_le_specialized_bound C hf.1 le_rfl hd le_rfl).trans (hG g)
  have h' : (C f.natDegree g d g : ℝ) ≤ G g := by exact_mod_cast this
  have h₁ := h f hs g d g hf.2 F hF x hx
  dsimp only at h₁ ⊢
  linarith

theorem integral_bound_of_specialized_bound {F : Type} [Field F] [NumberField F] {C : ℕ → ℕ → ℕ → ℕ}
    (h : separable_int_polynomial_estimate_condition F C) (hG : ∀ b, specialize_arithmetic_bound (fun e H _ n => C e H n) b ≤ G b) (g₀ : ℕ) :
    field_solution_bound F G g₀ := by
  intro g f _ hf hs x hx
  have := (neg_le_specialized_bound (fun e H _ n => C e H n) hf.1 le_rfl le_rfl le_rfl).trans (hG g)
  have h' : (C f.natDegree g g : ℝ) ≤ G g := by exact_mod_cast this
  linarith [h f hs g g hf.2 x hx]

theorem integral_bound_of_field_condition {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : polynomial_bound_spec_2 A)
    (hG : ∀ b, specialize_arithmetic_bound A b ≤ G b) {F : Type} [Field F] [NumberField F] {g₀ : ℕ}
    (hF : genus_field_condition g₀ F) : field_solution_bound F G g₀ := by
  intro g f hg hf hs x hx
  have := (mul_le_specialize_arithmetic_bound A hf.1 le_rfl (hF.1.trans hg) le_rfl).trans (hG g)
  have h' : ((g : ℝ) + 1) * A f.natDegree g (finrank ℚ F) g ≤ G g := by exact_mod_cast this
  have hD : |(discr F : ℝ)| ≤ g := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hF.2.trans hg
  have hL : Real.log |(discr F : ℝ)| ≤ g := (Real.log_le_self (abs_nonneg _)).trans hD
  have h₁ := h f hs g _ g hf.2 F rfl x hx
  dsimp only at h₁
  nlinarith [Nat.cast_nonneg (α := ℝ) (A f.natDegree g (finrank ℚ F) g)]

theorem uniform_bound_of_diagonal_bound {K : ℕ → ℕ → ℕ → ℕ} (h : uniform_polynomial_bound_condition_2 K)
    (hG : ∀ g e, e ≤ g → K e g g ≤ G g) : extension_growth_bound_2 G := by
  intro g f hf hs a b hab eva_108
  refine (h f hs g g hf.2 a b hab eva_108).trans ?_
  gcongr
  exact hG g _ hf.1

end Corollaries_1.NumberFieldPolynomials_4
