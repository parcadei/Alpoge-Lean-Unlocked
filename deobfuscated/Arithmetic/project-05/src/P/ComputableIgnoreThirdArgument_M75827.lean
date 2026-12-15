module
public import P.ExceptionalMono_M93893

@[expose] public section

namespace Corollaries_1.NumberFieldPolynomials_4

open NumberField w_arith.V.EffectiveForm_1

variable {B B' : ℕ → ℕ} {b b' : ℕ}

theorem uniform_integer_condition.mono (h : uniform_integer_condition b) (hb : b ≤ b') : uniform_integer_condition b' :=
  fun M hM => h M (hb.trans hM)

theorem field_polynomial_bound_condition_2.mono (h : field_polynomial_bound_condition_2 B) (hB : ∀ g, B g ≤ B' g) :
    field_polynomial_bound_condition_2 B' :=
  fun r hr f h₁ h₂ h₃ h₄ => h r hr f h₁ h₂ h₃ fun i hi => h₄ i (hi.trans_le (hB r))

theorem diagonal_bound_condition.mono (h : diagonal_bound_condition B) (hB : ∀ g, B g ≤ B' g) :
    diagonal_bound_condition B' :=
  fun r hr f h₁ h₂ h₃ => h r hr f h₁ h₂ fun i hi => h₃ i (hi.trans_le (hB r))

theorem auxiliary_polynomial_bound_condition.mono (h : auxiliary_polynomial_bound_condition B) (hB : ∀ g, B g ≤ B' g) : auxiliary_polynomial_bound_condition B' :=
  fun r hr f h₁ h₂ h₃ => h r hr f h₁ h₂ fun i hi => h₃ i (hi.trans_le (hB r))

theorem nonsquare_polynomial_test_bound.mono (h : nonsquare_polynomial_test_bound B) (hB : ∀ g, B g ≤ B' g) :
    nonsquare_polynomial_test_bound B' :=
  fun r f h₁ h₂ h₃ => h r f h₁ h₂ fun i hi => h₃ i (hi.trans_le (hB r))

theorem fixed_number_field_bound.mono (h : fixed_number_field_bound b) (hb : b ≤ b') :
    fixed_number_field_bound b' :=
  fun g h₁ h₂ a c hc h₃ => h g h₁ h₂ a c hc fun i hi => h₃ i (hi.trans_le hb)

section Field

variable {F : Type} [Field F] [NumberField F] {g : ℕ}

theorem number_field_parameter_condition_3.mono (h : number_field_parameter_condition_3 F g b) (hb : b ≤ b') : number_field_parameter_condition_3 F g b' :=
  fun d f α β h₁ h₂ h₃ h₄ h₅ h₆ n hn => h d f α β h₁ h₂ h₃ h₄ h₅ h₆ n (hb.trans hn)

theorem eventual_projective_orbit_place_condition.mono (h : eventual_projective_orbit_place_condition F g b) (hb : b ≤ b') :
    eventual_projective_orbit_place_condition F g b' :=
  fun d f α β h₁ h₂ h₃ h₄ h₅ h₆ n hn => h d f α β h₁ h₂ h₃ h₄ h₅ h₆ n (hb.trans hn)

theorem number_field_parameter_bound_spec.mono (h : number_field_parameter_bound_spec F B) (hB : ∀ g, B g ≤ B' g) :
    number_field_parameter_bound_spec F B' := fun g hg => (h g hg).mono (hB g)

theorem number_field_bound_spec_2.mono (h : number_field_bound_spec_2 F B)
    (hB : ∀ g, B g ≤ B' g) : number_field_bound_spec_2 F B' := fun g hg => (h g hg).mono (hB g)

end Field

theorem uniform_field_parameter_and_growth_bound.mono (h : uniform_field_parameter_and_growth_bound B)
    (hB : ∀ g, B g ≤ B' g) : uniform_field_parameter_and_growth_bound B' :=
  fun g F _ _ hF => ⟨(h g F hF).1.mono (hB g), (h g F hF).2.mono (hB g)⟩

theorem eventual_primitive_prime_divisor_bound.mono (h : eventual_primitive_prime_divisor_bound B)
    (hB : ∀ g, B g ≤ B' g) : eventual_primitive_prime_divisor_bound B' :=
  fun g f α h₁ h₂ h₃ h₄ n hn => h g f α h₁ h₂ h₃ h₄ n ((hB g).trans hn)

theorem bounded_tuple_condition.mono {α : Type} [PseudoMetricSpace α] {n : ℕ} {T : Set α} {p : Fin n → α}
    (h : bounded_tuple_condition b T p) (hb : b ≤ b') : bounded_tuple_condition b' T p :=
  fun z hz i => (h z hz i).mono hb

theorem planar_set_line_count_condition.mono (h : planar_set_line_count_condition B) (hB : ∀ g, B g ≤ B' g) : planar_set_line_count_condition B' :=
  fun g S hS a b c hab u w h₁ h₂ h₃ h₄ => (h g S hS a b c hab u w h₁ h₂ h₃ h₄).mono (hB g)

theorem polynomial_height_bound_condition.mono (h : polynomial_height_bound_condition B) (hB : ∀ g, B g ≤ B' g) :
    polynomial_height_bound_condition B' :=
  fun g S hS c r hr u w h₁ h₂ h₃ h₄ => (h g S hS c r hr u w h₁ h₂ h₃ h₄).mono (hB g)

theorem planar_counting_bound.mono (h : planar_counting_bound B) (hB : ∀ g, B g ≤ B' g) :
    planar_counting_bound B' :=
  fun g S p hp => (h g S p hp).imp (·.mono (hB g))
    fun ⟨Γ, h₁, h₂, h₃⟩ => ⟨Γ, h₁, h₂, h₃.mono (hB g)⟩

theorem uniform_coefficient_bound_1.mono (h : uniform_coefficient_bound_1 B) (hB : ∀ g, B g ≤ B' g) :
    uniform_coefficient_bound_1 B' := fun g S p hp => (h g S p hp).imp_right (·.mono (hB g))

theorem polynomial_reduction_bound_condition.mono (h : polynomial_reduction_bound_condition B) (hB : ∀ g, B g ≤ B' g) :
    polynomial_reduction_bound_condition B' :=
  fun g S p hp => (h g S p hp).imp (fun ⟨Γ, h₁, h₂, h₃⟩ => ⟨Γ, h₁, h₂, h₃.mono (hB g)⟩)
    (·.mono (hB g))

theorem polynomial_bound_condition_5.mono (h : polynomial_bound_condition_5 B) (hB : ∀ g, B g ≤ B' g) :
    polynomial_bound_condition_5 B' :=
  fun g S p hp => (h g S p hp).imp_right (·.trans (by exact_mod_cast hB g))

theorem diagonal_growth_bound_condition.mono (h : diagonal_growth_bound_condition B) (hB : ∀ g, B g ≤ B' g) :
    diagonal_growth_bound_condition B' :=
  fun g S p hp => (h g S p hp).imp fun _ hP => ⟨hP.1, hP.2.1.trans (hB g), hP.2.2⟩

theorem polynomial_height_bound_condition_2.mono (h : polynomial_height_bound_condition_2 B) (hB : ∀ g, B g ≤ B' g) :
    polynomial_height_bound_condition_2 B' := by
  intro g S p hp x ρ hρ
  obtain ⟨y, hy⟩ := h g S p hp x ρ hρ
  refine ⟨y, (Metric.ball_subset_ball ?_).trans hy⟩
  gcongr
  exact hB g

theorem polynomial_complexity_bound_condition.mono (h : polynomial_complexity_bound_condition B) (hB : ∀ g, B g ≤ B' g) :
    polynomial_complexity_bound_condition B' :=
  fun g P h₁ h₂ x y h₃ => exceptional_mono_1 (h g P h₁ h₂ x y h₃) (hB g)

theorem uniform_planar_bound.mono (h : uniform_planar_bound B) (hB : ∀ g, B g ≤ B' g) :
    uniform_planar_bound B' :=
  fun g P h₁ h₂ h₃ x y h₄ => exceptional_mono_1 (h g P h₁ h₂ h₃ x y h₄) (hB g)

theorem bounded_elimination_condition.mono (h : bounded_elimination_condition b) (hb : b ≤ b') :
    bounded_elimination_condition b' :=
  fun x y h₁ h₂ h₃ h₄ => exceptional_mono_1 (h x y h₁ h₂ h₃ h₄) hb

theorem computable_ignore_third_argument {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun p : ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2) :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2.2 :=
  (hK.comp (Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
    (Computable.snd.comp (Computable.snd.comp Computable.snd))))).of_eq fun _ => rfl

theorem computable_combined_metric_bound {A : ℕ → ℕ → ℕ → ℕ → ℕ} {K : ℕ → ℕ → ℕ → ℕ}
    (hA : Computable fun p : ℕ × ℕ × ℕ × ℕ => A p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hK : Computable fun p : ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2) :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => A p.1 p.2.1 p.2.2.1 p.2.2.2 + K p.1 p.2.1 p.2.2.2 :=
  Primrec.nat_add.to_comp.comp hA (computable_ignore_third_argument hK)

theorem computable_sum_bound {C : ℕ → ℕ → ℕ} (hB : Computable B) (hC : Computable₂ C) :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => B p.1 + C p.1 p.2.2.1 :=
  Primrec.nat_add.to_comp.comp (hB.comp Computable.fst)
    (hC.comp Computable.fst (Computable.fst.comp (Computable.snd.comp Computable.snd)))

end Corollaries_1.NumberFieldPolynomials_4
