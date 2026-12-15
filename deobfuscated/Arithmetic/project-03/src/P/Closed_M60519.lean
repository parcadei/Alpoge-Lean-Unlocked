module
public import P.IntegralFrameRootEstimate_M00850

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

abbrev indexed_polynomial_data_1 (ι : Type) : Type 1 := ∀ (R : Type) [CommRing R], (ι → R) → Prop

abbrev polynomial_family_type_1 (ι : Type) : Type 1 := ∀ (R : Type) [CommRing R], (ι → R) → R[X][Y]

variable {ι ι' : Type}

def Closed_1 (P : indexed_polynomial_data_1 ι) : Prop :=
  ∃ I : Ideal (MvPolynomial ι ℤ), ∀ (R : Type) [CommRing R] (x : ι → R),
    P R x ↔ ∀ q ∈ I, MvPolynomial.aeval x q = 0

def ring_relation_condition (E : polynomial_family_type_1 ι) : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (x : ι → R),
    E S (fun l => f (x l)) = (E R x).map (mapRingHom f)

private theorem pointed_extension_power_series_relation {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : ι → R)
    (q : MvPolynomial ι ℤ) : f (MvPolynomial.aeval x q) = MvPolynomial.aeval (fun l => f (x l)) q := by
  have := congrArg (fun g : MvPolynomial ι ℤ →ₐ[ℤ] S => g q) (MvPolynomial.comp_aeval x f.toIntAlgHom)
  simpa using this

private theorem closed_of_polynomial_equations {P : indexed_polynomial_data_1 ι} (T : Set (MvPolynomial ι ℤ))
    (hT : ∀ (R : Type) [CommRing R] (x : ι → R), P R x ↔ ∀ q ∈ T, MvPolynomial.aeval x q = 0) : Closed_1 P := by
  refine ⟨Ideal.span T, fun R _ x => (hT R x).trans ⟨fun h q hq => ?_, fun h q hq => h q (Ideal.subset_span hq)⟩⟩
  have hle : Ideal.span T ≤ RingHom.ker (MvPolynomial.aeval x) :=
    Ideal.span_le.mpr fun q hq => RingHom.mem_ker.mpr (h q hq)
  exact RingHom.mem_ker.mp (hle hq)

namespace ring_relation_condition

variable {E E' : polynomial_family_type_1 ι}

theorem exists_complex_lattice_realization (l : ι) : ring_relation_condition fun _ _ x => C (C (x l)) := by
  intro R S _ _ f x
  simp

theorem natCast (n : ℕ) : ring_relation_condition (ι := ι) fun R _ _ => (n : R[X][Y]) := by
  intro R S _ _ f x
  simp

theorem tendsto_of_flat_valuation_transfer : ring_relation_condition (ι := ι) fun R _ _ => (1 : R[X][Y]) := by
  intro R S _ _ f x
  simp

theorem ring_relation_add : ring_relation_condition (ι := ι) fun R _ _ => (C X : R[X][Y]) := by
  intro R S _ _ f x
  simp

theorem ring_relation_mul : ring_relation_condition (ι := ι) fun R _ _ => (Y : R[X][Y]) := by
  intro R S _ _ f x
  simp

theorem add (h : ring_relation_condition E) (h' : ring_relation_condition E') : ring_relation_condition fun R _ x => E R x + E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_add]

theorem fg_adjoin_and_is_transcendence_basis (h : ring_relation_condition E) (h' : ring_relation_condition E') : ring_relation_condition fun R _ x => E R x - E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_sub]

theorem mul (h : ring_relation_condition E) (h' : ring_relation_condition E') : ring_relation_condition fun R _ x => E R x * E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_mul]

theorem pow (h : ring_relation_condition E) (n : ℕ) : ring_relation_condition fun R _ x => E R x ^ n := by
  intro R S _ _ f x
  simp only [h R S f x, Polynomial.map_pow]

theorem pol_100 {α : Type} (s : Finset α) {E : α → polynomial_family_type_1 ι} (h : ∀ a ∈ s, ring_relation_condition (E a)) :
    ring_relation_condition fun R _ x => ∑ a ∈ s, E a R x := by
  intro R S _ _ f x
  rw [Polynomial.map_sum]
  exact Finset.sum_congr rfl fun a ha => h a ha R S f x

theorem witt_filtration_finset_prod {α : Type} (s : Finset α) {E : α → polynomial_family_type_1 ι} (h : ∀ a ∈ s, ring_relation_condition (E a)) :
    ring_relation_condition fun R _ x => ∏ a ∈ s, E a R x := by
  intro R S _ _ f x
  rw [Polynomial.map_prod]
  exact Finset.prod_congr rfl fun a ha => h a ha R S f x

theorem derivative_coeff_bound (h : ring_relation_condition E) : ring_relation_condition fun R _ x => Polynomial.derivative (E R x) := by
  intro R S _ _ f x
  simp only [h R S f x, Polynomial.derivative_map]

theorem polynomial_family_transform (h : ring_relation_condition E) : ring_relation_condition fun R _ x => w_arith.scalar_extension_condition_1.polynomial_family_transform (E R x) := by
  intro R S _ _ f x
  simp only [h R S f x, transform_map_2]

theorem scalar_extension_combine (h : ring_relation_condition E) (h' : ring_relation_condition E') : ring_relation_condition fun R _ x => w_arith.scalar_extension_condition_1.scalar_extension_combine (E R x) (E' R x) := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, scalar_extension_combine_map]

theorem scalar_extension_ternary {E'' : polynomial_family_type_1 ι} (h : ring_relation_condition E) (h' : ring_relation_condition E') (h'' : ring_relation_condition E'') :
    ring_relation_condition fun R _ x => w_arith.scalar_extension_condition_1.scalar_extension_ternary (E R x) (E' R x) (E'' R x) := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, h'' R S f x, scalar_extension_ternary_map]

theorem submodule_limit_model_mod_by_monic (h : ring_relation_condition E) (h' : ring_relation_condition E') (hm : ∀ (R : Type) [CommRing R] (x : ι → R), (E' R x).Monic) :
    ring_relation_condition fun R _ x => E R x %ₘ E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_modByMonic _ (hm R x)]

theorem ring_relation_div_monic (h : ring_relation_condition E) (h' : ring_relation_condition E') (hm : ∀ (R : Type) [CommRing R] (x : ι → R), (E' R x).Monic) :
    ring_relation_condition fun R _ x => E R x /ₘ E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_divByMonic _ (hm R x)]

private theorem bivariate_swap_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (p : R[X][Y]) :
    Bivariate.swap (p.map (mapRingHom f)) = (Bivariate.swap p).map (mapRingHom f) := by
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' => simp only [Polynomial.map_add, map_add, hp, hp']
  | monomial n q =>
    induction q using Polynomial.induction_on' with
    | add q q' hq hq' => simp only [Polynomial.map_add, map_add, hq, hq']
    | monomial m r => simp [Polynomial.map_monomial, Bivariate.swap_monomial_monomial]

theorem swap (h : ring_relation_condition E) : ring_relation_condition fun R _ x => Bivariate.swap (E R x) := by
  intro R S _ _ f x
  simp only [h R S f x, bivariate_swap_map]

theorem ring_relation_const_coeff (h : ring_relation_condition E) (j : ℕ) : ring_relation_condition fun R _ x => C ((E R x).coeff j) := by
  intro R S _ _ f x
  simp [h R S f x, Polynomial.coeff_map]

theorem coeff (h : ring_relation_condition E) (i j : ℕ) : ring_relation_condition fun R _ x => C (C (((E R x).coeff j).coeff i)) := by
  intro R S _ _ f x
  simp [h R S f x, Polynomial.coeff_map]

theorem coordinate_reindex_condition {d : ℕ} (l : degree_polynomial_data d → ι) : ring_relation_condition fun _ _ x => w_arith.scalar_extension_condition_1.coordinate_reindex_condition fun q => x (l q) := by
  intro R S _ _ f x
  exact reconstruct_coefficients_map f _

theorem polynomial_bound_reindex {d : ℕ} (l : degree_polynomial_data d → ι) :
    ring_relation_condition fun _ _ x => w_arith.scalar_extension_condition_1.polynomial_bound_reindex fun q => x (l q) := by
  intro R S _ _ f x
  exact coordinate_polynomial_map f _

theorem indexed_bivariate_polynomial (n : ℕ) (a : Fin (n + 1) × Fin (n - 1)) :
    ring_relation_condition (ι := ι) fun R _ _ => w_arith.scalar_extension_condition_1.indexed_bivariate_polynomial R n a := by
  intro R S _ _ f x
  simp [w_arith.scalar_extension_condition_1.indexed_bivariate_polynomial, Polynomial.map_monomial]

theorem comp (h : ring_relation_condition E) (j : ι → ι') : ring_relation_condition fun R _ x => E R fun l => x (j l) := by
  intro R S _ _ f x
  exact h R S f fun l => x (j l)

private theorem eq_map_universal_polynomial (h : ring_relation_condition E) (R : Type) [CommRing R] (x : ι → R) :
    E R x = (E (MvPolynomial ι ℤ) MvPolynomial.X).map (mapRingHom (MvPolynomial.aeval x).toRingHom) := by
  have hx : (fun l => (MvPolynomial.aeval x).toRingHom (MvPolynomial.X l : MvPolynomial ι ℤ)) = x := funext fun l => by
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
  have := h (MvPolynomial ι ℤ) R (MvPolynomial.aeval x).toRingHom MvPolynomial.X
  rwa [hx] at this

end ring_relation_condition

namespace Closed_1

variable {P Q : indexed_polynomial_data_1 ι} {E E' : polynomial_family_type_1 ι}

theorem congr (h : Closed_1 P) (hPQ : ∀ (R : Type) [CommRing R] (x : ι → R), P R x ↔ Q R x) : Closed_1 Q := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun R _ x => (hPQ R x).symm.trans (hI R x)⟩

theorem integral_frame_root_estimate (h : ring_relation_condition E) : Closed_1 fun R _ x => E R x = 0 := by
  refine closed_of_polynomial_equations (Set.range fun p : ℕ × ℕ => ((E (MvPolynomial ι ℤ) MvPolynomial.X).coeff p.2).coeff p.1)
    fun R _ x => ?_
  rw [h.eq_map_universal_polynomial R x, Set.forall_mem_range]
  constructor
  · intro hE p
    have := congrArg (fun u : R[X][Y] => (u.coeff p.2).coeff p.1) hE
    simpa [Polynomial.coeff_map] using this
  · intro hE
    ext j i
    simpa [Polynomial.coeff_map] using hE (i, j)

theorem eq (h : ring_relation_condition E) (h' : ring_relation_condition E') : Closed_1 fun R _ x => E R x = E' R x :=
  (integral_frame_root_estimate (h.fg_adjoin_and_is_transcendence_basis h')).congr fun _ _ _ => sub_eq_zero

theorem eval_mem_complexity_filtration (q q' : MvPolynomial ι ℤ) :
    Closed_1 fun _ _ x => MvPolynomial.aeval x q = MvPolynomial.aeval x q' :=
  closed_of_polynomial_equations {q - q'} fun _ _ x => by simp [sub_eq_zero]

theorem galois_prime_set_estimate (h : ring_relation_condition E) (h' : ring_relation_condition E') (hm : ∀ (R : Type) [CommRing R] (x : ι → R), (E R x).Monic) :
    Closed_1 fun R _ x => E R x ∣ E' R x :=
  (integral_frame_root_estimate (h'.submodule_limit_model_mod_by_monic h hm)).congr fun R _ x => Polynomial.modByMonic_eq_zero_iff_dvd (hm R x)

theorem eve_100 (h : Closed_1 P) (h' : Closed_1 Q) : Closed_1 fun R _ x => P R x ∧ Q R x := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, blo_104⟩ := h'
  refine closed_of_polynomial_equations ((I : Set (MvPolynomial ι ℤ)) ∪ J) fun R _ x => ?_
  rw [hI R x, blo_104 R x]
  simp only [Set.mem_union, SetLike.mem_coe]
  exact ⟨fun hx q hq => hq.elim (hx.1 q) (hx.2 q), fun hx => ⟨fun q hq => hx q (.inl hq), fun q hq => hx q (.inr hq)⟩⟩

theorem forall' {α : Sort*} {P : α → indexed_polynomial_data_1 ι} (h : ∀ a, Closed_1 (P a)) : Closed_1 fun R _ x => ∀ a, P a R x := by
  choose I hI using h
  refine closed_of_polynomial_equations (⋃ a, (I a : Set (MvPolynomial ι ℤ))) fun R _ x => ?_
  simp only [hI _ R x, Set.mem_iUnion, SetLike.mem_coe]
  exact ⟨fun hx q ⟨a, hq⟩ => hx a q hq, fun hx a q hq => hx q ⟨a, hq⟩⟩

theorem comp (h : Closed_1 P) (j : ι → ι') : Closed_1 fun R _ x => P R fun l => x (j l) := by
  obtain ⟨I, hI⟩ := h
  refine closed_of_polynomial_equations (MvPolynomial.rename j '' (I : Set (MvPolynomial ι ℤ))) fun R _ x => ?_
  rw [hI R, Set.forall_mem_image]
  simp only [MvPolynomial.aeval_rename, SetLike.mem_coe]
  rfl

theorem map (h : Closed_1 P) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {x : ι → R} (hx : P R x) :
    P S fun l => f (x l) := by
  obtain ⟨I, hI⟩ := h
  refine (hI S _).mpr fun q hq => ?_
  rw [← pointed_extension_power_series_relation, (hI R x).mp hx q hq, map_zero]

theorem monic_relation_from_pointwise_bounds (h : Closed_1 P) {R Ω : Type} [CommRing R] {S : Ω → Type} [∀ o, CommRing (S o)]
    (f : ∀ o, R →+* S o) (hf : ∀ r, (∀ o, f o r = 0) → r = 0) {x : ι → R} (hx : ∀ o, P (S o) fun l => f o (x l)) :
    P R x := by
  obtain ⟨I, hI⟩ := h
  refine (hI R x).mpr fun q hq => hf _ fun o => ?_
  rw [pointed_extension_power_series_relation]
  exact (hI (S o) _).mp (hx o) q hq

theorem linear_combination_size_bound {α : Type} [DecidableEq α] {d : ℕ} (l : α → degree_polynomial_data d → ι) {v : α → polynomial_family_type_1 ι}
    (h : ∀ a, ring_relation_condition (v a)) : Closed_1 fun R _ x => coefficient_family_condition (fun a q => x (l a q)) fun a => v a R x := by
  refine forall' fun a => forall' fun b => ?_
  have hE : ring_relation_condition fun R _ x =>
      ∑ q : degree_polynomial_data d, C (C (x (l a q))) * C (C (((v b R x).coeff q.1.2.val).coeff q.1.1.val)) :=
    ring_relation_condition.pol_100 _ fun q _ => (ring_relation_condition.exists_complex_lattice_realization _).mul ((h b).coeff _ _)
  refine (eq hE (ring_relation_condition.natCast (if a = b then 1 else 0))).congr fun R _ x => ?_
  have hc : (((if a = b then 1 else 0 : ℕ)) : R[X][Y]) = C (C (if a = b then 1 else 0)) := by
    split_ifs <;> simp
  simp only [← map_mul, ← map_sum, hc, C_inj]
  rfl

end Closed_1

end w_arith.scalar_extension_condition_1
