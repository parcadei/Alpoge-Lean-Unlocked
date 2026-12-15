import Mathlib

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.FieldPolynomials

open Filter Polynomial

abbrev polynomial_filter_index (β : Type) : Type := Germ ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) β

variable {A B : Type}

def map_polynomial_filter [Semiring A] [Semiring B] (φ : ℕ → A →+* B) : polynomial_filter_index A →+* polynomial_filter_index B where
  toFun g := Germ.map₂ (fun (ψ : A →+* B) a => ψ a) (φ : polynomial_filter_index (A →+* B)) g
  map_one' := congrArg (fun g : ℕ → B => (g : polynomial_filter_index B)) (funext fun n => map_one (φ n))
  map_mul' a b := Germ.inductionOn₂ a b fun a b =>
    congrArg (fun g : ℕ → B => (g : polynomial_filter_index B)) (funext fun n => map_mul (φ n) (a n) (b n))
  map_zero' := congrArg (fun g : ℕ → B => (g : polynomial_filter_index B)) (funext fun n => map_zero (φ n))
  map_add' a b := Germ.inductionOn₂ a b fun a b =>
    congrArg (fun g : ℕ → B => (g : polynomial_filter_index B)) (funext fun n => map_add (φ n) (a n) (b n))

theorem polynomial_filter_map_apply [Semiring A] [Semiring B] (φ : ℕ → A →+* B) (a : ℕ → A) :
    map_polynomial_filter φ (a : polynomial_filter_index A) = ((fun n => φ n (a n) : ℕ → B) : polynomial_filter_index B) := rfl

def exists_rational_shift_diagonal (A : Type) [Semiring A] : A →+* polynomial_filter_index A :=
  (Germ.coeRingHom _).comp (Pi.constRingHom ℕ A)

theorem diagonal_eq_const [Semiring A] (a : A) : exists_rational_shift_diagonal A a = ((fun _ => a : ℕ → A) : polynomial_filter_index A) := rfl

theorem polynomial_filter_map_injective [Semiring A] [Semiring B] (φ : ℕ → A →+* B)
    (h : ∀ n, Function.Injective (φ n)) : Function.Injective (map_polynomial_filter φ) := by
  intro a b
  refine Germ.inductionOn₂ a b fun a b hab => ?_
  rw [polynomial_filter_map_apply, polynomial_filter_map_apply, Germ.coe_eq] at hab
  exact Germ.coe_eq.mpr (hab.mono fun n hn => h n hn)

theorem coe_pointwise_div {F : Type} [Field F] (a b : ℕ → F) :
    ((fun n => a n / b n : ℕ → F) : polynomial_filter_index F) = (a : polynomial_filter_index F) / b := rfl

theorem infinite_eq_set_of_filter_eq {a b : ℕ → A} (h : (a : polynomial_filter_index A) = b) : {n | a n = b n}.Infinite :=
  fun hf => hf.notMem_hyperfilter (Germ.coe_eq.mp h)

def polynomial_filter_hom (A : Type) [CommSemiring A] : (polynomial_filter_index A)[X] →+* polynomial_filter_index A[X] :=
  eval₂RingHom (map_polynomial_filter fun _ => C) (exists_rational_shift_diagonal _ X)

theorem germ_coeff_eq_coeff [CommSemiring A] (p : (polynomial_filter_index A)[X]) (k : ℕ) :
    Germ.map (fun q : A[X] => q.coeff k) (polynomial_filter_hom A p) = p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, coeff_add, ← hp, ← hq]
    refine Germ.inductionOn₂ (polynomial_filter_hom A p) (polynomial_filter_hom A q) fun a b => ?_
    exact congrArg (fun g : ℕ → A => (g : polynomial_filter_index A)) (funext fun n => coeff_add _ _ _)
  | monomial m a =>
    refine Germ.inductionOn a fun a => ?_
    rw [polynomial_filter_hom, coe_eval₂RingHom, eval₂_monomial, polynomial_filter_map_apply, diagonal_eq_const, ← Germ.coe_pow,
      ← Germ.coe_mul, Germ.map_coe, coeff_monomial]
    by_cases hk : m = k
    · subst hk
      simp only [↓reduceIte]
      exact congrArg (fun g : ℕ → A => (g : polynomial_filter_index A)) (funext fun n => by simp)
    · simp only [hk, ↓reduceIte]
      exact congrArg (fun g : ℕ → A => (g : polynomial_filter_index A)) (funext fun n => by simp [coeff_X_pow, Ne.symm hk])

theorem polynomial_germ_injective [CommRing A] : Function.Injective (polynomial_filter_hom A) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext k
  rw [← germ_coeff_eq_coeff, hp, Polynomial.coeff_zero]
  exact congrArg (fun g : ℕ → A => (g : polynomial_filter_index A)) (funext fun _ => Polynomial.coeff_zero k)

theorem eval_filter_polynomial {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (t : ℕ → F)
    (ht : ∀ n, Transcendental Ω (t n)) :
    Function.Injective (eval₂RingHom (map_polynomial_filter fun _ => algebraMap Ω F) (t : polynomial_filter_index F)) := by
  have he : eval₂RingHom (map_polynomial_filter fun _ => algebraMap Ω F) (t : polynomial_filter_index F) =
      (map_polynomial_filter fun n => eval₂RingHom (algebraMap Ω F) (t n)).comp (polynomial_filter_hom Ω) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · refine Germ.inductionOn a fun a => ?_
      simp [polynomial_filter_hom, polynomial_filter_map_apply]
    · simp [polynomial_filter_hom, diagonal_eq_const, polynomial_filter_map_apply]
  rw [he]
  refine (polynomial_filter_map_injective _ fun n => ?_).comp polynomial_germ_injective
  have := transcendental_iff_injective.mp (ht n)
  exact fun a b h => this (by simpa [aeval_def] using h)

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.FieldPolynomials
