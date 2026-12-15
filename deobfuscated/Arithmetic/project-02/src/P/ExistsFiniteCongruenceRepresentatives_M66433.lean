module
public import P.PairedBoundsOfIterateLe_M82058

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.prime_ring_polynomial_factorization_condition
open MvPolynomial TrivSqZeroExt

section Thickening
variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

scoped instance : Module Aᵐᵒᵖ Ω[A⁄k] := Module.compHom _ (RingEquiv.toOpposite A).symm.toRingHom

scoped instance : IsCentralScalar A Ω[A⁄k] := ⟨fun _ _ => rfl⟩

scoped instance : SMulCommClass A Aᵐᵒᵖ Ω[A⁄k] := ⟨fun a b m => smul_comm a b.unop m⟩

scoped instance : IsScalarTower k Aᵐᵒᵖ Ω[A⁄k] := ⟨fun c a m => smul_assoc c a.unop m⟩

def universal_taylor_map : A →ₐ[k] TrivSqZeroExt A Ω[A⁄k] where
  toFun t := inl t + inr (KaehlerDifferential.D k A t)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp [add_comm]
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp [add_add_add_comm]
  commutes' c := by ext <;> simp [algebraMap_eq_inl']

theorem polynomial_at_element (t : A) : universal_taylor_map (k := k) t = inl t + inr (KaehlerDifferential.D k A t) := rfl

variable {R : Type} [CommRing R] [Algebra k R] (φ : A →ₐ[k] DualNumber R)

abbrev induced_algebra : Algebra A R := ((fstHom k R R).comp φ).toRingHom.toAlgebra

def jacobian_corrected_partial_derivation : letI := induced_algebra φ; Derivation k A R :=
  letI := induced_algebra φ
  Derivation.mk' { toFun := fun t => (φ t).snd
                   map_add' := fun a b => by rw [map_add, snd_add]
                   map_smul' := fun c a => by rw [map_smul, snd_smul]; rfl }
    fun a b => by
      change (φ (a * b)).snd = (φ a).fst * (φ b).snd + (φ b).fst * (φ a).snd
      rw [map_mul, snd_mul]; simp [mul_comm]

def differential_add_hom : Ω[A⁄k] →+ R :=
  letI := induced_algebra φ
  haveI : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k R c = (φ (algebraMap k A c)).fst
    rw [AlgHom.commutes, algebraMap_eq_inl', fst_inl]
  (Derivation.liftKaehlerDifferential (jacobian_corrected_partial_derivation φ)).toAddMonoidHom

theorem differential_map_apply_derivation (t : A) : differential_add_hom φ (KaehlerDifferential.D k A t) = (φ t).snd := by
  letI := induced_algebra φ
  haveI : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k R c = (φ (algebraMap k A c)).fst
    rw [AlgHom.commutes, algebraMap_eq_inl', fst_inl]
  exact Derivation.liftKaehlerDifferential_comp_D (jacobian_corrected_partial_derivation φ) t

theorem differential_map_smul (a : A) (w : Ω[A⁄k]) : differential_add_hom φ (a • w) = (φ a).fst * differential_add_hom φ w := by
  letI := induced_algebra φ
  haveI : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k R c = (φ (algebraMap k A c)).fst
    rw [AlgHom.commutes, algebraMap_eq_inl', fst_inl]
  exact (Derivation.liftKaehlerDifferential (jacobian_corrected_partial_derivation φ)).map_smul a w

def differential_to_dual_number : TrivSqZeroExt A Ω[A⁄k] →ₐ[k] DualNumber R where
  toFun w := inl (φ w.fst).fst + inr (differential_add_hom φ w.snd)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp [differential_map_smul] <;> ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp [add_add_add_comm]
  commutes' c := by ext <;> simp [algebraMap_eq_inl']

theorem polynomial_lift_apply_1 (t : A) : differential_to_dual_number φ (universal_taylor_map t) = φ t := by
  ext <;> simp [differential_to_dual_number, polynomial_at_element, differential_map_apply_derivation]

theorem polynomial_lift_inl (t : A) : differential_to_dual_number φ (inl t) = inl (φ t).fst := by
  ext <;> simp [differential_to_dual_number]

theorem mem_span_differentials_of_generators {n : Type} (u : n → A) (hu : ∀ t, t ∈ Algebra.adjoin k (Set.range u)) (w : Ω[A⁄k]) :
    w ∈ Submodule.span A (Set.range fun l => KaehlerDifferential.D k A (u l)) := by
  have key : ∀ t : A, KaehlerDifferential.D k A t ∈
      Submodule.span A (Set.range fun l => KaehlerDifferential.D k A (u l)) := by
    intro t
    induction hu t using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; exact Submodule.subset_span ⟨l, rfl⟩
    | algebraMap c => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [Derivation.leibniz]; exact add_mem (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hx)
  have h : Submodule.span A (Set.range (KaehlerDifferential.D k A)) ≤
      Submodule.span A (Set.range fun l => KaehlerDifferential.D k A (u l)) :=
    Submodule.span_le.2 (by rintro _ ⟨t, rfl⟩; exact key t)
  rw [KaehlerDifferential.span_range_derivation] at h
  exact h Submodule.mem_top

end Thickening

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : PolynomialGroupFunctor ρ)

theorem exists_finite_congruence_representatives_1 {o : Fin (r + 1)} {e : Fin (r + 1) → k} (h0 : T.EtaleSolution (0 : T.WittCoordinateLift k) o e) {b : Fin (r + 1)}
    (hb : T.AnalyticGroupCoordinatesAtOne b) :
    ∃ c : Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k,
      ∀ (R : Type) [CommRing R] [Algebra k R] (x y : Fin (r + 1) → R) (P Q : T.WittCoordinateLift (DualNumber R)),
        T.EtaleSolution P b (fun l => inl (x l) + inr (y l)) → T.EtaleSolution Q b (fun l => inl (x l)) →
        T.EtaleSolution (P - Q) o fun a => inl (algebraMap k R (e a)) + inr (∑ l, aeval x (c a l) * y l) := by
  classical
  let J : Ideal (MvPolynomial (Fin (r + 1)) k) := Ideal.span (insert (X b - 1) (Set.range ρ))
  let A := MvPolynomial (Fin (r + 1)) k ⧸ J
  let u : Fin (r + 1) → A := fun l => Ideal.Quotient.mk J (X l)
  have uniform_intermediate_valuation_condition_1 : ∀ p, aeval u p = Ideal.Quotient.mk J p := fun p => by
    have h := mv_aeval_comp_alg_hom (Ideal.Quotient.mkₐ k J) X p
    rw [aeval_X_left_apply] at h
    exact h
  have valuation_polynomial_data : u b = 1 := by
    show Ideal.Quotient.mk J (X b) = 1
    rw [← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have h_le_6514 : ∀ i, aeval u (ρ i) = 0 := fun i => by
    rw [uniform_intermediate_valuation_condition_1, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have hadj : ∀ t : A, t ∈ Algebra.adjoin k (Set.range u) := by
    intro t
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective t
    induction p using MvPolynomial.induction_on with
    | C c => exact Subalgebra.algebraMap_mem _ c
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  obtain ⟨matrix_index_condition, h_loc_14659⟩ := T.exists_etale_solution hb valuation_polynomial_data h_le_6514
  let Z := T.map universal_taylor_map matrix_index_condition - T.map (inlAlgHom k A Ω[A⁄k]) matrix_index_condition
  have h_diff : T.map (fstHom k A Ω[A⁄k]) Z = 0 := by
    rw [map_sub, map_map_witt_lift T _ _ (AlgHom.id k A) (fun t => by simp [polynomial_at_element]),
      map_map_witt_lift T _ _ (AlgHom.id k A) (fun t => rfl), sub_self]
  obtain ⟨z, hz⟩ := exists_etale_solution_lift T (fstHom k A Ω[A⁄k]) (fun t => ⟨inl t, rfl⟩)
    (fun s hs => nilpotent_of_fst_eq_zero hs) Z ⟨_, by rw [h_diff]; exact zero_etale_solution T h0 A⟩
  have h_loc_8531 : ∀ a, (z a).fst = algebraMap k A (e a) := fun a =>
    congrFun (etale_solution_unique T (T.etale_solution_map_iff _ hz) (by rw [h_diff]; exact zero_etale_solution T h0 A)) a
  choose c' hc' using fun a => (Submodule.mem_span_range_iff_exists_fun A).1 (mem_span_differentials_of_generators u hadj (z a).snd)
  choose c hc using fun a l => Ideal.Quotient.mk_surjective (c' a l)
  refine ⟨c, fun R _ _ x y P Q hP hQ => ?_⟩
  have exists_det_difference_representation : J ≤ RingHom.ker (aeval fun l => inl (x l) + inr (y l) : MvPolynomial (Fin (r + 1)) k →ₐ[k] _) := by
    rw [Ideal.span_le]
    rintro p (rfl | ⟨i, rfl⟩)
    · have h1 := (T.etale_solution_reindex_iff hP).1
      simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, aeval_X, map_one] at h1 ⊢
      rw [h1, sub_self]
    · exact (T.etale_solution_reindex_iff hP).2 i
  let φ : A →ₐ[k] DualNumber R :=
    Ideal.Quotient.liftₐ J (aeval fun l => inl (x l) + inr (y l)) fun p hp => exists_det_difference_representation hp
  have hφ : ∀ p, φ (Ideal.Quotient.mk J p) = aeval (fun l => inl (x l) + inr (y l)) p := fun p => rfl
  have hfst : ∀ p, (aeval (fun l => (inl (x l) + inr (y l) : DualNumber R)) p).fst = aeval x p := fun p => by
    have h := mv_aeval_comp_alg_hom (fstHom k R R) (fun l => inl (x l) + inr (y l)) p
    have hx : (fun l => fstHom k R R (inl (x l) + inr (y l))) = x := funext fun l => by simp
    rw [hx] at h
    exact h.symm
  have h_loc_15447 : T.map φ matrix_index_condition = P :=
    etale_solution_eq T (T.etale_solution_map_iff φ h_loc_14659) hP (funext fun l => by show φ (Ideal.Quotient.mk J (X l)) = _; rw [hφ, aeval_X])
  have h_ne_zero_1053 : T.map ((inlAlgHom k R R).comp ((fstHom k R R).comp φ)) matrix_index_condition = Q :=
    etale_solution_eq T (T.etale_solution_map_iff _ h_loc_14659) hQ (funext fun l => by
      show inl (φ (Ideal.Quotient.mk J (X l))).fst = _; rw [hφ, aeval_X]; simp)
  have hPQ : T.map (differential_to_dual_number φ) Z = P - Q := by
    rw [map_sub, map_map_witt_lift T _ _ φ (polynomial_lift_apply_1 φ),
      map_map_witt_lift T _ _ ((inlAlgHom k R R).comp ((fstHom k R R).comp φ)) (fun t => polynomial_lift_inl φ t),
      h_loc_15447, h_ne_zero_1053]
  refine hPQ ▸ etale_solution_congr_1 T (T.etale_solution_map_iff _ hz) (funext fun a => ?_)
  have hza : z a = inl (algebraMap k A (e a)) + inr (∑ l, c' a l • KaehlerDifferential.D k A (u l)) := by
    ext
    · simp [h_loc_8531]
    · simp [hc']
  rw [hza]
  ext
  · simp [differential_to_dual_number, AlgHom.commutes, algebraMap_eq_inl']
  · simp only [differential_to_dual_number, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, snd_add, snd_inl,
      snd_inr, zero_add, map_sum, differential_map_smul, differential_map_apply_derivation]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hc a l, hφ, hfst]
    show _ * (φ (Ideal.Quotient.mk J (X l))).snd = _
    rw [hφ, aeval_X]
    simp

end Corollaries_1.LogCotangent_1.prime_ring_polynomial_factorization_condition
