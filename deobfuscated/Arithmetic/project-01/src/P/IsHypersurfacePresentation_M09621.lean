import P.NumberFieldCoordinateConditions_M63426

set_option autoImplicit false
noncomputable section
namespace estimate_le_of_index_le.ConvexCoordinateChart
open MvPolynomial
class period_endomorphism_algebra (T : Type) where
  cd : T → ℕ
  inj : Function.Injective cd
open period_endomorphism_algebra
instance : period_endomorphism_algebra Unit := ⟨fun _ => 0, fun _ _ _ => rfl⟩
instance : period_endomorphism_algebra ℕ := ⟨id, fun _ _ h => h⟩
instance : period_endomorphism_algebra ℤ := ⟨Encodable.encode, Encodable.encode_injective⟩
instance (n : ℕ) : period_endomorphism_algebra (Fin n) := ⟨Fin.val, Fin.val_injective⟩
instance (T : Type) [period_endomorphism_algebra T] : period_endomorphism_algebra (Option T) := ⟨fun o => Encodable.encode (o.map cd), Encodable.encode_injective.comp (Option.map_injective inj)⟩
instance (S T : Type) [period_endomorphism_algebra S] [period_endomorphism_algebra T] : period_endomorphism_algebra (S × T) := ⟨fun p => Encodable.encode (p.map cd cd), Encodable.encode_injective.comp (inj.prodMap inj)⟩
instance (S T : Type) [period_endomorphism_algebra S] [period_endomorphism_algebra T] : period_endomorphism_algebra (S ⊕ T) := ⟨fun p => Encodable.encode (p.map cd cd), Encodable.encode_injective.comp (inj.sumMap inj)⟩
instance (n : ℕ) (T : Type) [period_endomorphism_algebra T] : period_endomorphism_algebra (Fin n → T) := ⟨fun x => Encodable.encode (List.ofFn (cd ∘ x)), fun _ _ h => inj.comp_left (List.ofFn_injective (Encodable.encode_injective h))⟩
def exists_iterate_close_to_constant (t u : ℕ → ℂ) (n : ℕ) : ℂ := if n % 2 = 0 then t (n / 2) else u (n / 2)
structure ArithmeticGraphSystem where
  G : (ℕ → (ℕ → ℂ) → Prop) → Prop
  add : G fun _ t => t 0 = t 1 + t 2
  mul : G fun _ t => t 0 = t 1 * t 2
  nat : ∀ p, PrimrecPred p → G fun k _ => p k
  not : ∀ P, G P → G fun k t => ¬ P k t
  and : ∀ P Q, G P → G Q → G fun k t => P k t ∧ Q k t
  exists_polynomial_lift_with_support : ∀ P (g : ℕ → ℕ) (v : ℕ → ℕ → ℕ), G P → Primrec g → Primrec₂ v → G fun k t => P (g k) (t ∘ v k)
  exists_uniform_lattice_bound_1 : ∀ P (b : ℕ → ℕ), G P → Primrec b → G fun k t => ∀ n < b k, P (k.pair n) t
  all : ∀ P (b : ℕ → ℕ), G P → Primrec b → G fun k t => ∀ u : ℕ → ℂ, (∀ n, b k ≤ n → u n = 0) → P k (exists_iterate_close_to_constant t u)
  search : ∀ P, G P → (∀ k t, ∃ N, P (Nat.pair k N) t) → ∃ g : ℕ → ℕ, Computable g ∧ ∀ k t, ∃ N ≤ g k, P (Nat.pair k N) t
def polynomial_relation_condition_18 : Prop := Nonempty ArithmeticGraphSystem
def polynomial_expression_condition : Prop := estimate_le_of_index_le.computable_window_witness_bound → polynomial_relation_condition_18
structure BoundedCoefficientFamily where
  L : ArithmeticGraphSystem
  α : Type
  enc : α → ℕ
  arr : α → ℕ → ℂ
abbrev top (L : ArithmeticGraphSystem) : BoundedCoefficientFamily := ⟨L, ℕ × (ℕ → ℂ), Prod.fst, Prod.snd⟩
section
variable (Γ : BoundedCoefficientFamily) (ι : Γ.α → Type) [∀ a, period_endomorphism_algebra (ι a)]
abbrev BoundedCoefficientFamily.reindex_sigma_of_admissible : BoundedCoefficientFamily := ⟨Γ.L, Σ a, ι a, fun z => (Γ.enc z.1).pair (cd z.2), fun z => Γ.arr z.1⟩
abbrev BoundedCoefficientFamily.valuation_nat_eq_one_of_comap_eq : BoundedCoefficientFamily := ⟨Γ.L, Σ a, ι a → ℂ, fun z => Γ.enc z.1, fun z => exists_iterate_close_to_constant (Γ.arr z.1) (Function.extend cd z.2 0)⟩
def DefinableFormula (P : Γ.α → Prop) : Prop := ∃ P', Γ.L.G P' ∧ ∀ a, P a ↔ P' (Γ.enc a) (Γ.arr a)
def IsTerm (F : Γ.α → ℂ) : Prop := DefinableFormula (Γ.valuation_nat_eq_one_of_comap_eq fun _ => Unit) fun z => z.2 () = F z.1
def SelfAdjointLieProjection : Prop := ∃ (b : ℕ → ℕ) (m : ℕ → ℕ → Prop), Primrec b ∧ PrimrecRel m ∧ ∀ a, (∀ i : ι a, cd i < b (Γ.enc a)) ∧ ∀ n, m (Γ.enc a) n ↔ ∃ i : ι a, cd i = n
variable {ι}
def IsHypersurfacePresentation (v : ∀ a, ι a) : Prop := ∃ g : ℕ → ℕ, Primrec g ∧ ∀ a, cd (v a) = g (Γ.enc a)
abbrev GeometricallyPrimeLinearPresentation (v : Γ.α → ℕ) : Prop := IsHypersurfacePresentation Γ v
def IntegralFieldRealization (p : Γ.α → Prop) : Prop := ∃ q : ℕ → Prop, PrimrecPred q ∧ ∀ a, p a ↔ q (Γ.enc a)
abbrev complex_coordinate_condition (x : ∀ a, ι a → ℂ) : Prop := IsTerm (Γ.reindex_sigma_of_admissible ι) fun z => x z.1 z.2
abbrev RationalBoxApproximation (S : ∀ a, Set (ι a → ℂ)) : Prop := DefinableFormula (Γ.valuation_nat_eq_one_of_comap_eq ι) fun z => z.2 ∈ S z.1
def complex_coordinate_families_condition (P : ∀ a, MvPolynomial (ι a) ℂ) : Prop := (∃ N, GeometricallyPrimeLinearPresentation Γ N ∧ ∀ a, (P a).totalDegree ≤ N a) ∧ IsTerm (Γ.valuation_nat_eq_one_of_comap_eq ι) fun z => eval z.2 (P z.1)
def DifferentialLieComparison (Δ : BoundedCoefficientFamily) (σ : Δ.α → Γ.α) : Prop := Δ.L = Γ.L ∧ GeometricallyPrimeLinearPresentation Δ (Γ.enc ∘ σ) ∧ ∃ v, Primrec₂ v ∧ ∀ b, Γ.arr (σ b) = Δ.arr b ∘ v (Δ.enc b)
end
def coefficient_ratio_formula {ι : Type} [Fintype ι] {N : ℕ} (c : (Fin N → Option ι) → ℂ) : MvPolynomial ι ℂ := ∑ w, C (c w) * ∏ j, (w j).elim 1 X
def derivation_eq_on_transcendence_basis {ι : Type} [period_endomorphism_algebra ι] (A : ℕ) (i : ι) : ℤ := (Denumerable.ofNat (List ℤ) A).getD (cd i) 0
def bounded_family_principle (Φ : ∀ (Γ : BoundedCoefficientFamily) (ι : Γ.α → Type) [∀ a, period_endomorphism_algebra (ι a)], Prop) : Prop := ∀ (Γ : BoundedCoefficientFamily) (ι : Γ.α → Type) [∀ a, period_endomorphism_algebra (ι a)], Φ Γ ι
def derivation_tower_condition_1 (Φ : ∀ (Γ : BoundedCoefficientFamily) (ι : Γ.α → Type) [∀ a, period_endomorphism_algebra (ι a)] [∀ a, Fintype (ι a)], Prop) : Prop :=
  ∀ (Γ : BoundedCoefficientFamily) (ι : Γ.α → Type) [∀ a, period_endomorphism_algebra (ι a)] [∀ a, Fintype (ι a)], SelfAdjointLieProjection Γ ι → Φ Γ ι

def nested_polynomial_condition : Prop := bounded_family_principle fun Γ ι => DifferentialLieComparison Γ Γ id ∧ DifferentialLieComparison Γ (Γ.reindex_sigma_of_admissible ι) Sigma.fst ∧ DifferentialLieComparison Γ (Γ.valuation_nat_eq_one_of_comap_eq ι) Sigma.fst ∧ (IsHypersurfacePresentation (Γ.reindex_sigma_of_admissible ι) fun z => z.2) ∧ (complex_coordinate_condition (Γ.valuation_nat_eq_one_of_comap_eq ι) fun z => z.2) ∧
  ∀ Δ σ, DifferentialLieComparison Γ Δ σ → (∀ Θ τ, DifferentialLieComparison Δ Θ τ → DifferentialLieComparison Γ Θ (σ ∘ τ)) ∧ (∀ v : ∀ b, ι (σ b), IsHypersurfacePresentation Δ v → DifferentialLieComparison (Γ.reindex_sigma_of_admissible ι) Δ fun b => ⟨σ b, v b⟩) ∧
    (DifferentialLieComparison (Γ.valuation_nat_eq_one_of_comap_eq ι) (Δ.valuation_nat_eq_one_of_comap_eq fun b => ι (σ b)) fun z => ⟨σ z.1, z.2⟩) ∧ (∀ P, DefinableFormula Γ P → DefinableFormula Δ fun b => P (σ b)) ∧ (∀ F, IsTerm Γ F → IsTerm Δ fun b => F (σ b)) ∧ (∀ p, IntegralFieldRealization Γ p → IntegralFieldRealization Δ fun b => p (σ b)) ∧
    (SelfAdjointLieProjection Γ ι → SelfAdjointLieProjection Δ fun b => ι (σ b)) ∧ (∀ v : ∀ a, ι a, IsHypersurfacePresentation Γ v → IsHypersurfacePresentation Δ fun b => v (σ b)) ∧ ∀ P : ∀ a, MvPolynomial (ι a) ℂ, complex_coordinate_families_condition Γ P → complex_coordinate_families_condition Δ fun b => P (σ b)
def definable_formula_closure_condition : Prop := (∀ Γ P Q, DefinableFormula Γ P → (DefinableFormula Γ fun a => ¬ P a) ∧ (DefinableFormula Γ Q → DefinableFormula Γ fun a => P a ∧ Q a)) ∧ (∀ Γ p, IntegralFieldRealization Γ p → DefinableFormula Γ p) ∧ derivation_tower_condition_1 fun Γ ι =>
  (∀ P : ∀ a, ι a → Prop, (DefinableFormula (Γ.reindex_sigma_of_admissible ι) fun z => P z.1 z.2) → DefinableFormula Γ fun a => ∀ i, P a i) ∧ ∀ P : ∀ a, (ι a → ℂ) → Prop, (DefinableFormula (Γ.valuation_nat_eq_one_of_comap_eq ι) fun z => P z.1 z.2) →
    (DefinableFormula Γ fun a => ∀ x, P a x) ∧ ∀ x, complex_coordinate_condition Γ x → DefinableFormula Γ fun a => P a (x a)
def polynomial_support_condition_2 : Prop := bounded_family_principle fun Γ ι => ∀ (κ : Γ.α → Type) [∀ a, period_endomorphism_algebra (κ a)] (n : Γ.α → ℕ), SelfAdjointLieProjection Γ (fun _ => Unit) ∧ (GeometricallyPrimeLinearPresentation Γ n → SelfAdjointLieProjection Γ fun a => Fin (n a)) ∧
  (SelfAdjointLieProjection Γ ι → (SelfAdjointLieProjection Γ fun a => Option (ι a)) ∧ (GeometricallyPrimeLinearPresentation Γ n → SelfAdjointLieProjection Γ fun a => Fin (n a) → ι a) ∧ (SelfAdjointLieProjection Γ κ → (SelfAdjointLieProjection Γ fun a => ι a × κ a) ∧ SelfAdjointLieProjection Γ fun a => ι a ⊕ κ a)) ∧
  (∀ v : ∀ a, Fin (n a), IsHypersurfacePresentation Γ v ↔ GeometricallyPrimeLinearPresentation Γ fun a => (v a).1) ∧ (∀ v : ∀ a, ι a × κ a, IsHypersurfacePresentation Γ v ↔ (IsHypersurfacePresentation Γ fun a => (v a).1) ∧ IsHypersurfacePresentation Γ fun a => (v a).2) ∧
  (∀ (w : ∀ a, Fin (n a) → ι a) i, IsHypersurfacePresentation Γ w → IsHypersurfacePresentation Γ i → IsHypersurfacePresentation Γ fun a => w a (i a)) ∧ (∀ v : ∀ a, ι a, IsHypersurfacePresentation Γ v → (IsHypersurfacePresentation Γ fun a => some (v a)) ∧ (IsHypersurfacePresentation Γ fun a => (.inl (v a) : ι a ⊕ κ a)) ∧ (IsHypersurfacePresentation Γ fun a => (.inr (v a) : κ a ⊕ ι a)) ∧ (∀ v', IsHypersurfacePresentation Γ v' → IntegralFieldRealization Γ fun a => v a = v' a) ∧
    ∀ A, GeometricallyPrimeLinearPresentation Γ A → IsHypersurfacePresentation Γ fun a => derivation_eq_on_transcendence_basis (A a) (v a)) ∧ IsHypersurfacePresentation Γ fun a => (none : Option (ι a))
def finite_fiber_closure : Prop := (∀ (Γ : BoundedCoefficientFamily) u v, GeometricallyPrimeLinearPresentation Γ u → GeometricallyPrimeLinearPresentation Γ v → (∀ g : ℕ → ℕ → ℕ, Primrec₂ g → GeometricallyPrimeLinearPresentation Γ fun a => g (u a) (v a)) ∧ (GeometricallyPrimeLinearPresentation Γ fun a => u a ^ v a) ∧ (IsHypersurfacePresentation Γ fun a => (u a : ℤ)) ∧
    ∀ p, PrimrecRel p → IntegralFieldRealization Γ fun a => p (u a) (v a)) ∧ (∀ (Γ : BoundedCoefficientFamily) (z : Γ.α → ℤ), IsHypersurfacePresentation Γ z → GeometricallyPrimeLinearPresentation Γ fun a => (z a).natAbs) ∧
  (∀ Γ p q, IntegralFieldRealization Γ p → (IntegralFieldRealization Γ fun a => ¬ p a) ∧ (IntegralFieldRealization Γ q → IntegralFieldRealization Γ fun a => p a ∧ q a) ∧ ∀ [DecidablePred p], GeometricallyPrimeLinearPresentation Γ fun a => if p a then 1 else 0) ∧ (∀ Γ, GeometricallyPrimeLinearPresentation Γ Γ.enc) ∧ derivation_tower_condition_1 fun Γ ι =>
    (∀ g : ∀ a, ι a → ℕ, (GeometricallyPrimeLinearPresentation (Γ.reindex_sigma_of_admissible ι) fun z => g z.1 z.2) → GeometricallyPrimeLinearPresentation Γ fun a => ∑ i, g a i) ∧ ∀ p : ∀ a, ι a → Prop, (IntegralFieldRealization (Γ.reindex_sigma_of_admissible ι) fun z => p z.1 z.2) → IntegralFieldRealization Γ fun a => ∀ i, p a i
def polynomial_reduction_property_2 : Prop := (∀ Γ F G, IsTerm Γ F → IsTerm Γ G → (DefinableFormula Γ fun a => F a = G a) ∧ (IsTerm Γ fun a => F a + G a) ∧ (IsTerm Γ fun a => F a * G a) ∧ (IsTerm Γ fun a => F a - G a) ∧
    (∀ n, GeometricallyPrimeLinearPresentation Γ n → IsTerm Γ fun a => F a ^ n a) ∧ ∀ p [DecidablePred p], DefinableFormula Γ p → IsTerm Γ fun a => if p a then F a else G a) ∧ (∀ (Γ : BoundedCoefficientFamily) (z : Γ.α → ℤ), IsHypersurfacePresentation Γ z → IsTerm Γ fun a => z a) ∧
  (∀ (Γ : BoundedCoefficientFamily) n, GeometricallyPrimeLinearPresentation Γ n → IsTerm Γ fun a => Γ.arr a (n a)) ∧ derivation_tower_condition_1 fun Γ ι => ∀ x : ∀ a, ι a → ℂ, complex_coordinate_condition Γ x → (IsTerm Γ fun a => ∑ i, x a i) ∧ (IsTerm Γ fun a => ∏ i, x a i) ∧ (complex_coordinate_condition Γ fun a (o : Option (ι a)) => o.elim 1 (x a)) ∧
    (∀ (κ : Γ.α → Type) [∀ a, period_endomorphism_algebra (κ a)] (y : ∀ a, κ a → ℂ), complex_coordinate_condition Γ y → complex_coordinate_condition Γ fun a => Sum.elim (x a) (y a)) ∧
    (∀ F : ∀ a, (ι a → ℂ) → ℂ, (IsTerm (Γ.valuation_nat_eq_one_of_comap_eq ι) fun z => F z.1 z.2) → IsTerm Γ fun a => F a (x a)) ∧
      ∀ (φ : ∀ a, (ι a → ℂ) → ι a → ℂ) n, (complex_coordinate_condition (Γ.valuation_nat_eq_one_of_comap_eq ι) fun z => φ z.1 z.2) → GeometricallyPrimeLinearPresentation Γ n → complex_coordinate_condition Γ fun a => (φ a)^[n a] (x a)
def bounded_integer_quantification_condition : Prop := derivation_tower_condition_1 fun Γ ι => ∀ N, GeometricallyPrimeLinearPresentation Γ N → (∀ P : Γ.α → ℕ → Prop, (DefinableFormula (Γ.reindex_sigma_of_admissible fun _ => ℕ) fun z => P z.1 z.2) → DefinableFormula Γ fun a => ∃ n ≤ N a, P a n) ∧
  ∀ P : ∀ a, (ι a → ℤ) → Prop, (DefinableFormula (Γ.reindex_sigma_of_admissible fun _ => ℕ) fun z => P z.1 (derivation_eq_on_transcendence_basis z.2)) → DefinableFormula Γ fun a => ∃ c : ι a → ℤ, (∀ i, (c i).natAbs ≤ N a) ∧ P a c
def field_valuation_hypothesis : Prop := derivation_tower_condition_1 fun Γ ι => (∀ N, GeometricallyPrimeLinearPresentation Γ N → (∀ a (R : MvPolynomial (ι a) ℂ), R.totalDegree ≤ N a ↔ ∃ c : (Fin (N a) → _) → ℂ, R = coefficient_ratio_formula c) ∧
    (∀ c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ, complex_coordinate_condition Γ c → complex_coordinate_families_condition Γ fun a => coefficient_ratio_formula (c a)) ∧ ∀ a (T : Set (MvPolynomial (ι a) ℂ)), (∀ A ∈ T, A.totalDegree ≤ N a) →
      ∃ c : (Fin (N a) → Option (ι a)) × (Fin (N a) → Option (ι a)) → ℂ, ∀ x, (∀ A ∈ T, eval x A = 0) ↔ ∀ w, eval x (coefficient_ratio_formula fun w' => c (w, w')) = 0) ∧
  ∀ P : ∀ a, MvPolynomial (ι a) ℂ, complex_coordinate_families_condition Γ P → (∀ i, IsHypersurfacePresentation Γ i → complex_coordinate_families_condition Γ fun a => pderiv (i a) (P a)) ∧ (RationalBoxApproximation Γ fun a => {u : Unit → ℂ | ∃ m, (P a).coeff m = u ()}) ∧ DefinableFormula Γ fun a => Irreducible (P a)
def computable_uniform_bound_condition : Prop := ∀ (L : ArithmeticGraphSystem) (P : ℕ × (ℕ → ℂ) → ℕ → Prop) (b : ℕ → ℕ), Primrec b → (DefinableFormula ((top L).reindex_sigma_of_admissible fun _ => ℕ) fun z => P z.1 z.2) → (∀ a, Monotone (P a) ∧ ∃ N, P a N) →
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ k a, a.1 ≤ b k → P a (G k)

structure NormalLevelSubgroup : Prop where
  mor : nested_polynomial_condition
  derivation_pairing_1 : definable_formula_closure_condition
  prime_power_move_estimate : polynomial_support_condition_2
  num : finite_fiber_closure
  homogeneous_term_weight : polynomial_reduction_property_2
  bdd : bounded_integer_quantification_condition
  cont_diff_and_polynomial_of_linear_generators : field_valuation_hypothesis

end estimate_le_of_index_le.ConvexCoordinateChart
