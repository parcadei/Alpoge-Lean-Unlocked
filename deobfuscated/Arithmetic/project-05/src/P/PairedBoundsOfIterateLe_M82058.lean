module
public import P.BaseChangeCompatibility_M89142

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.prime_ring_polynomial_factorization_condition
open MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : PolynomialGroupFunctor ρ)

def derivation_of_leibniz_2 {A R : Type} [CommRing A] [Algebra k A] [CommRing R] [Algebra k R] (g : A →ₐ[k] R) (δ : A → R)
    (log_height_add_le_of_finrank_le : ∀ a b, δ (a + b) = δ a + δ b) (hmul : ∀ a b, δ (a * b) = g a * δ b + g b * δ a)
    (hc : ∀ c : k, δ (algebraMap k A c) = 0) : A →ₐ[k] DualNumber R where
  toFun a := inl (g a) + inr (δ a)
  map_one' := by
    have := hc 1
    rw [map_one] at this
    ext <;> simp [this]
  map_mul' a b := by ext <;> simp [hmul] <;> ring
  map_zero' := by
    have h0 : δ 0 = 0 := by simpa using log_height_add_le_of_finrank_le 0 0
    ext <;> simp [h0]
  map_add' a b := by ext <;> simp [log_height_add_le_of_finrank_le]
  commutes' c := by ext <;> simp [hc, algebraMap_eq_inl']

theorem derivation_lift_apply {A R : Type} [CommRing A] [Algebra k A] [CommRing R] [Algebra k R] (g : A →ₐ[k] R)
    (δ : A → R) (log_height_add_le_of_finrank_le hmul hc) (a : A) : derivation_of_leibniz_2 g δ log_height_add_le_of_finrank_le hmul hc a = inl (g a) + inr (δ a) := rfl

def derivation_to_dual_numbers_1 {L : Type} [CommRing L] [Algebra k L] (D : Derivation k L L) : L →ₐ[k] DualNumber L :=
  derivation_of_leibniz_2 (AlgHom.id k L) D (fun a b => D.map_add a b)
    (fun a b => by simp [D.leibniz, smul_eq_mul]) (fun c => D.map_algebraMap c)

theorem derivation_to_dual_numbers_apply {L : Type} [CommRing L] [Algebra k L] (D : Derivation k L L) (t : L) :
    derivation_to_dual_numbers_1 D t = inl t + inr (D t) := rfl

theorem etale_solution_unique {R : Type} [CommRing R] [Algebra k R] {P : T.WittCoordinateLift R} {j} {x y : Fin (r + 1) → R}
    (hx : T.EtaleSolution P j x) (hy : T.EtaleSolution P j y) : x = y := by
  have h := T.integral_scheme_condition_1 hx hy
  rwa [(T.etale_solution_reindex_iff hx).1, one_smul] at h

theorem etale_solution_congr_1 {R : Type} [CommRing R] [Algebra k R] {P : T.WittCoordinateLift R} {j} {x y : Fin (r + 1) → R}
    (hx : T.EtaleSolution P j x) (h : x = y) : T.EtaleSolution P j y := h ▸ hx

theorem zero_etale_solution {o : Fin (r + 1)} {e : Fin (r + 1) → k} (h0 : T.EtaleSolution (0 : T.WittCoordinateLift k) o e) (R : Type) [CommRing R]
    [Algebra k R] : T.EtaleSolution (0 : T.WittCoordinateLift R) o fun l => algebraMap k R (e l) := by
  have h := T.etale_solution_map_iff (Algebra.ofId k R) h0
  rwa [map_zero] at h

theorem etale_solution_eq {R : Type} [CommRing R] [Algebra k R] {P Q : T.WittCoordinateLift R} {j} {x y : Fin (r + 1) → R}
    (hx : T.EtaleSolution P j x) (hy : T.EtaleSolution Q j y) (h : x = y) : P = Q := T.ext hx (h ▸ hy)

theorem map_map_witt_lift {R S U : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] [CommRing U] [Algebra k U]
    (f : R →ₐ[k] S) (f' : S →ₐ[k] U) (g : R →ₐ[k] U) (h : ∀ u, f' (f u) = g u) (P : T.WittCoordinateLift R) :
    T.map f' (T.map f P) = T.map g P := by
  rw [T.map_map]; have : f'.comp f = g := AlgHom.ext h
  rw [this]

theorem exists_etale_solution_lift {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (π : S →ₐ[k] R)
    (hπ : Function.Surjective π) (hnil : ∀ s, π s = 0 → IsNilpotent s) (P : T.WittCoordinateLift S) {j}
    (h : ∃ y, T.EtaleSolution (T.map π P) j y) : ∃ y, T.EtaleSolution P j y := by
  obtain ⟨I, hI⟩ := T.isOpen P j
  have h1 : I.map π = ⊤ := (hI R π).1 h
  obtain ⟨a, ha, harnack_imaginary_part⟩ := (Ideal.mem_map_iff_of_surjective π hπ).1 (h1 ▸ Submodule.mem_top : (1 : R) ∈ I.map π)
  have hn : IsNilpotent (a - 1) := hnil _ (by simp [harnack_imaginary_part])
  have hu : IsUnit a := by simpa using hn.isUnit_one_add
  have hI' : I = ⊤ := Ideal.eq_top_of_isUnit_mem I ha hu
  obtain ⟨y, hy⟩ := (hI S (AlgHom.id k S)).2 (by simp [hI'])
  exact ⟨y, by rwa [T.map_id] at hy⟩

theorem nilpotent_of_fst_eq_zero {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
    [IsCentralScalar R M] {s : TrivSqZeroExt R M} (h : s.fst = 0) : IsNilpotent s :=
  ⟨2, by ext <;> simp [pow_two, h]⟩

theorem mv_aeval_comp_alg_hom {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    (x : Fin (r + 1) → R) (p : MvPolynomial (Fin (r + 1)) k) : aeval (fun i => φ (x i)) p = φ (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

def paired_bounds_of_iterate_le (R : Type) [CommRing R] [Algebra k R] : DualNumber R →ₐ[k] DualNumber (DualNumber R) :=
  derivation_of_leibniz_2 ((inlAlgHom k R R).comp (fstHom k R R)) (fun u => inl u.snd) (fun a b => by simp)
    (fun a b => by ext <;> simp; ring) (fun c => by simp [algebraMap_eq_inl'])

theorem dual_number_bound (R : Type) [CommRing R] [Algebra k R] (u : DualNumber R) :
    paired_bounds_of_iterate_le (k := k) R u = inl (inl u.fst) + inr (inl u.snd) := rfl

def swap (R : Type) [CommRing R] [Algebra k R] : DualNumber (DualNumber R) →ₐ[k] DualNumber (DualNumber R) :=
  derivation_of_leibniz_2 (derivation_of_leibniz_2 ((fstHom k R R).comp (fstHom k (DualNumber R) (DualNumber R))) (fun s => s.snd.fst)
      (fun a b => by simp) (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl']))
    (fun s => inl s.fst.snd + inr s.snd.snd) (fun a b => by ext <;> simp <;> ring)
    (fun a b => by ext <;> simp [derivation_lift_apply] <;> ring) (fun c => by ext <;> simp [algebraMap_eq_inl'])

theorem dual_number_swap_apply (R : Type) [CommRing R] [Algebra k R] (s : DualNumber (DualNumber R)) :
    swap (k := k) R s = inl (inl s.fst.fst + inr s.snd.fst) + inr (inl s.fst.snd + inr s.snd.snd) := rfl

def dual_number_endomorphism (R : Type) [CommRing R] [Algebra k R] : DualNumber R →ₐ[k] DualNumber R :=
  derivation_of_leibniz_2 (fstHom k R R) (fun u => -u.snd) (fun a b => by simp; ring) (fun a b => by simp; ring)
    (fun c => by simp [algebraMap_eq_inl'])

theorem dual_number_algebra_identity (R : Type) [CommRing R] [Algebra k R] (u : DualNumber R) :
    dual_number_endomorphism (k := k) R u = inl u.fst + inr (-u.snd) := rfl

theorem etale_solution_dual_number {o : Fin (r + 1)} {e : Fin (r + 1) → k} (h0 : T.EtaleSolution (0 : T.WittCoordinateLift k) o e) (ht : T.etale_coordinate_condition_1 o e)
    {R : Type} [CommRing R] [Algebra k R] {m m' : Fin (r + 1) → R} {P Q : T.WittCoordinateLift (DualNumber R)}
    (hP : T.EtaleSolution P o fun a => inl (algebraMap k R (e a)) + inr (m a))
    (hQ : T.EtaleSolution Q o fun a => inl (algebraMap k R (e a)) + inr (m' a)) :
    T.EtaleSolution (P - Q) o fun a => inl (algebraMap k R (e a)) + inr (m a - m' a) := by
  have hN : T.EtaleSolution (T.map (dual_number_endomorphism R) Q) o fun a => inl (algebraMap k R (e a)) + inr (-m' a) :=
    etale_solution_congr_1 T (T.etale_solution_map_iff _ hQ) (by funext a; simp [dual_number_algebra_identity])
  have hz : Q + T.map (dual_number_endomorphism R) Q = 0 :=
    etale_solution_eq T (ht R m' (fun a => -m' a) Q _ hQ hN) (zero_etale_solution T h0 _) (by funext a; ext <;> simp [algebraMap_eq_inl'])
  have h := ht R m (fun a => -m' a) P _ hP hN
  rw [← neg_eq_of_add_eq_zero_right hz, ← sub_eq_add_neg] at h
  exact etale_solution_congr_1 T h (by funext a; simp [sub_eq_add_neg])

theorem witt_lift_etale_solution {R : Type} [CommRing R] [Algebra k R] {P : T.WittCoordinateLift R} {j} {x : Fin (r + 1) → R}
    (hP : T.EtaleSolution P j x) (hj : ¬T.AnalyticGroupCoordinatesAtOne j) (Q : T.WittCoordinateLift R) (i) (y : Fin (r + 1) → R) : T.EtaleSolution Q i y := by
  have : Subsingleton R := not_nontrivial_iff_subsingleton.mp fun h => hj (T.smooth_coordinates_of_affine_open hP)
  obtain ⟨I, hI⟩ := T.isOpen Q i
  obtain ⟨z, hz⟩ := (hI R (AlgHom.id k R)).2 (Subsingleton.elim _ _)
  rw [T.map_id] at hz
  exact etale_solution_congr_1 T hz (Subsingleton.elim _ _)

end Corollaries_1.LogCotangent_1.prime_ring_polynomial_factorization_condition
