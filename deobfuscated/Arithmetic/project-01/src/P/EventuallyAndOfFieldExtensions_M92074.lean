import Mathlib

namespace ind_102.K

open MvPolynomial

def satisfies_polynomial_system {A Ω J : Type} [CommRing A] [Field Ω] {ι : J → Type} (e : A →+* Ω)
    (S : Finset (MvPolynomial (Σ j, ι j) A)) (P : ∀ j, ι j → Ω) : Prop :=
  ∀ c : J → Ω, ∀ m ∈ S, eval₂ e (fun x => c x.1 * P x.1 x.2) m = 0

abbrev Bou_100 (A ι : Type) [CommRing A] : Type 1 :=
  ∀ (Ω : Type) [Field Ω], (A →+* Ω) → (ι → Ω) → Prop

def matrix_abs_value {A ι : Type} [CommRing A] (P : Bou_100 A ι) : Prop :=
  ∃ C : Set (PrimeSpectrum (MvPolynomial ι A)), Topology.IsConstructible C ∧
    ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (e : A →+* Ω) (x : ι → Ω),
      P Ω e x ↔ (⟨RingHom.ker (eval₂Hom e x), RingHom.ker_isPrime _⟩ : PrimeSpectrum _) ∈ C

variable {A A' ι κ : Type} [CommRing A] [CommRing A'] {P Q : Bou_100 A ι}

section
open PrimeSpectrum TensorProduct

theorem is_constructible_preimage_comap_1 {C : Set (PrimeSpectrum A)} (h : Topology.IsConstructible C) (φ : A →+* A') :
    Topology.IsConstructible (comap φ ⁻¹' C) := by
  obtain ⟨S, rfl⟩ := exists_constructibleSetData_iff.2 h
  exact S.toSet_map φ ▸ (S.map φ).isConstructible_toSet

theorem kernel_mem_iff_vanishing {Ω : Type} [Field Ω] (φ : A →+* Ω) (S : ConstructibleSetData A) :
    (⟨RingHom.ker φ, RingHom.ker_isPrime _⟩ : PrimeSpectrum A) ∈ S.toSet ↔
      ∃ c ∈ S, (∀ i, φ (c.g i) = 0) ∧ φ c.f ≠ 0 := by
  simp [ConstructibleSetData.toSet, BasicConstructibleSetData.toSet, Set.range_subset_iff,
    and_left_comm]

theorem tensor_product_fields_nontrivial_1 (K Ω L : Type) [Field K] [Field Ω] [Field L] [Algebra K Ω] [Algebra K L] :
    Nontrivial (Ω ⊗[K] L) := inferInstance

theorem exists_common_ring_of_field_maps {Ω L : Type} [Field Ω] [Field L] (φ : A →+* Ω) (ψ : A →+* L)
    (h : RingHom.ker φ = RingHom.ker ψ) : ∃ (T : Type) (_ : CommRing T) (_ : Nontrivial T)
      (i : Ω →+* T) (j : L →+* T), i.comp φ = j.comp ψ := by
  have := RingHom.ker_isPrime φ
  let K := FractionRing (A ⧸ RingHom.ker φ)
  have h2 : Function.Injective (Ideal.Quotient.lift (RingHom.ker φ) ψ fun _ ha => h.le ha) :=
    RingHom.lift_injective_of_ker_le_ideal _ _ h.ge
  let _ : Algebra K Ω := (IsFractionRing.lift φ.kerLift_injective).toAlgebra
  let _ : Algebra K L := (IsFractionRing.lift h2).toAlgebra
  refine ⟨Ω ⊗[K] L, inferInstance, tensor_product_fields_nontrivial_1 K Ω L, Algebra.TensorProduct.includeLeftRingHom,
    Algebra.TensorProduct.includeRight.toRingHom, RingHom.ext fun a => ?_⟩
  have e1 : φ a = algebraMap K Ω (algebraMap _ K (Ideal.Quotient.mk _ a)) :=
    (IsFractionRing.lift_algebraMap φ.kerLift_injective (Ideal.Quotient.mk _ a)).symm
  have e2 : ψ a = algebraMap K L (algebraMap _ K (Ideal.Quotient.mk _ a)) :=
    (IsFractionRing.lift_algebraMap h2 (Ideal.Quotient.mk _ a)).symm
  rw [RingHom.comp_apply, RingHom.comp_apply, e1, e2]
  exact (Algebra.TensorProduct.includeRight.commutes _).symm

theorem prime_comap_of_polynomial_specialization [Finite κ] {Ω : Type} [Field Ω] [IsAlgClosed Ω] (φ : A →+* Ω)
    {C : Set (PrimeSpectrum (MvPolynomial κ A))} (h : Topology.IsConstructible C) {q} (hq : q ∈ C)
    (e : comap MvPolynomial.C q = ⟨RingHom.ker φ, RingHom.ker_isPrime _⟩) : ∃ y : κ → Ω,
      (⟨RingHom.ker (eval₂Hom φ y), RingHom.ker_isPrime _⟩ : PrimeSpectrum _) ∈ C := by
  obtain ⟨S, rfl⟩ := exists_constructibleSetData_iff.2 h
  let L := FractionRing (MvPolynomial κ A ⧸ q.asIdeal)
  let l : MvPolynomial κ A →+* L := (algebraMap _ L).comp (Ideal.Quotient.mk q.asIdeal)
  have hl : RingHom.ker l = q.asIdeal := by
    rw [RingHom.ker_comp_of_injective _ (IsFractionRing.injective _ L), Ideal.mk_ker]
  obtain ⟨c, hc, h1, h2⟩ := (kernel_mem_iff_vanishing l S).1 (by
    rwa [show (⟨RingHom.ker l, RingHom.ker_isPrime _⟩ : PrimeSpectrum _) = q from
      PrimeSpectrum.ext hl])
  obtain ⟨T, _, _, i, j, hij⟩ := exists_common_ring_of_field_maps φ (l.comp MvPolynomial.C) (by
    rw [← RingHom.comap_ker, hl]
    exact (congrArg PrimeSpectrum.asIdeal e).symm)
  by_contra! hn
  have h3 : map φ c.f ∈ (Ideal.span (Set.range fun k => map φ (c.g k))).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := Ω),
      MvPolynomial.mem_vanishingIdeal_iff]
    intro y hy
    by_contra h4
    refine hn y ((kernel_mem_iff_vanishing _ S).2 ⟨c, hc, fun k => ?_, ?_⟩)
    · simpa [aeval_def, eval₂_map] using hy _ (Ideal.subset_span ⟨k, rfl⟩)
    · simpa [aeval_def, eval₂_map] using h4
  have k : ∀ s, eval₂Hom i (fun k => j (l (X k))) (map φ s) = j (l s) := fun s =>
    RingHom.congr_fun (f := (eval₂Hom i fun k => j (l (X k))).comp (map φ)) (g := j.comp l)
      (ringHom_ext (fun a => by simpa using RingHom.congr_fun hij a) fun k => by simp) s
  obtain ⟨n, hn⟩ := h3
  have h5 := (Ideal.span_le (I := RingHom.ker (eval₂Hom i fun k => j (l (X k))))).2 (by
    rintro _ ⟨a, rfl⟩
    exact (k _).trans (by rw [h1, map_zero])) hn
  rw [RingHom.mem_ker, map_pow, k, ← map_pow, map_eq_zero_iff _ j.injective] at h5
  exact pow_ne_zero n h2 h5

end

theorem matrix_abs_value.congr (h : matrix_abs_value P) (k : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (e : A →+* Ω) x,
    P Ω e x ↔ Q Ω e x) : matrix_abs_value Q := by
  obtain ⟨C, h1, h2⟩ := h
  exact ⟨C, h1, fun Ω _ _ e x => (k Ω e x).symm.trans (h2 Ω e x)⟩

theorem matrix_abs_value.const (p : Prop) : matrix_abs_value (fun _ _ _ _ => p : Bou_100 A ι) := by
  by_cases h : p
  · exact ⟨Set.univ, .univ, fun _ _ _ _ _ => by simp [h]⟩
  · exact ⟨∅, .empty, fun _ _ _ _ _ => by simp [h]⟩

theorem matrix_abs_value.eq (s t : MvPolynomial ι A) : matrix_abs_value fun _ _ e x => eval₂ e x s = eval₂ e x t := by
  exact ⟨_, (PrimeSpectrum.isConstructible_basicOpen (f := s - t)).compl, fun _ _ _ _ _ => by
    simp [sub_eq_zero]⟩

theorem matrix_abs_value.prime_power_window_not (h : matrix_abs_value P) : matrix_abs_value fun Ω _ e x => ¬ P Ω e x := by
  obtain ⟨C, h1, h2⟩ := h
  exact ⟨Cᶜ, h1.compl, fun Ω _ _ e x => not_congr (h2 Ω e x)⟩

theorem matrix_abs_value.eve_100 (h : matrix_abs_value P) (k : matrix_abs_value Q) : matrix_abs_value fun Ω _ e x => P Ω e x ∧ Q Ω e x := by
  obtain ⟨C, h1, h2⟩ := h
  obtain ⟨D, shifted_commutator_sandwich_eq_zero, mul_106⟩ := k
  exact ⟨C ∩ D, h1.inter shifted_commutator_sandwich_eq_zero, fun Ω _ _ e x => and_congr (h2 Ω e x) (mul_106 Ω e x)⟩

theorem matrix_abs_value.lattice_spanning_witness_of_partition (h : matrix_abs_value P) (k : matrix_abs_value Q) : matrix_abs_value fun Ω _ e x => P Ω e x ∨ Q Ω e x := by
  obtain ⟨C, h1, h2⟩ := h
  obtain ⟨D, shifted_commutator_sandwich_eq_zero, mul_106⟩ := k
  exact ⟨C ∪ D, h1.union shifted_commutator_sandwich_eq_zero, fun Ω _ _ e x => or_congr (h2 Ω e x) (mul_106 Ω e x)⟩

theorem matrix_abs_value.projective_point_condition_mono (h : matrix_abs_value P) (k : matrix_abs_value Q) : matrix_abs_value fun Ω _ e x => P Ω e x → Q Ω e x := by
  exact (h.prime_power_window_not.lattice_spanning_witness_of_partition k).congr fun _ _ _ _ _ => imp_iff_not_or.symm

theorem matrix_abs_value.iff (h : matrix_abs_value P) (k : matrix_abs_value Q) : matrix_abs_value fun Ω _ e x => P Ω e x ↔ Q Ω e x := by
  exact ((h.projective_point_condition_mono k).eve_100 (k.projective_point_condition_mono h)).congr fun _ _ _ _ _ => iff_iff_implies_and_implies.symm

theorem matrix_abs_value.derivation_place_forall {α : Type} [Finite α] {P : α → Bou_100 A ι} (h : ∀ a, matrix_abs_value (P a)) :
    matrix_abs_value fun Ω _ e x => ∀ a, P a Ω e x := by
  choose C h1 h2 using h
  exact ⟨⋂ a, C a, .iInter h1, fun Ω _ _ e x =>
    (forall_congr' fun a => h2 a Ω e x).trans Set.mem_iInter.symm⟩

theorem matrix_abs_value.derivation_place_conditions_exists {α : Type} [Finite α] {P : α → Bou_100 A ι} (h : ∀ a, matrix_abs_value (P a)) :
    matrix_abs_value fun Ω _ e x => ∃ a, P a Ω e x := by
  choose C h1 h2 using h
  exact ⟨⋃ a, C a, .iUnion h1, fun Ω _ _ e x =>
    (exists_congr fun a => h2 a Ω e x).trans Set.mem_iUnion.symm⟩

theorem matrix_abs_value.subst (h : matrix_abs_value P) (φ : A →+* A') (t : ι → MvPolynomial κ A') :
    matrix_abs_value fun Ω _ e x => P Ω (e.comp φ) fun i => eval₂ e x (t i) := by
  obtain ⟨C, h1, h2⟩ := h
  refine ⟨_, is_constructible_preimage_comap_1 h1 (eval₂Hom (MvPolynomial.C.comp φ) t), fun Ω _ _ e x =>
    (h2 Ω _ _).trans (iff_of_eq (congrArg (· ∈ C) (PrimeSpectrum.ext ?_)))⟩
  refine Eq.trans (congrArg RingHom.ker (ringHom_ext (fun a => ?_) fun i => ?_))
    (RingHom.comap_ker _ _).symm <;> simp

theorem matrix_abs_value.exists_integral_reindexing (h : matrix_abs_value P) (s : ι → κ) : matrix_abs_value fun Ω _ e x => P Ω e fun i => x (s i) := by
  exact (h.subst (RingHom.id A) fun i => X (s i)).congr fun _ _ _ _ _ => by simp

theorem matrix_abs_value.ex [Finite κ]
    {P : ∀ (Ω : Type) [Field Ω], (A →+* Ω) → (ι → Ω) → (κ → Ω) → Prop}
    (h : matrix_abs_value fun Ω _ e (x : ι ⊕ κ → Ω) => P Ω e (fun i => x (.inl i)) fun i => x (.inr i)) :
    matrix_abs_value fun Ω _ e x => ∃ y, P Ω e x y := by
  obtain ⟨C, h1, h2⟩ := h
  let ψ : MvPolynomial (ι ⊕ κ) A →+* MvPolynomial κ (MvPolynomial ι A) :=
    eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) (Sum.elim (fun i => MvPolynomial.C (X i)) X)
  have h3 := is_constructible_preimage_comap_1 h1 ψ
  have key : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (e : A →+* Ω) (x : ι → Ω) (y : κ → Ω),
      P Ω e x y ↔ (⟨RingHom.ker (eval₂Hom (eval₂Hom e x) y), RingHom.ker_isPrime _⟩ :
        PrimeSpectrum _) ∈ PrimeSpectrum.comap ψ ⁻¹' C := fun Ω _ _ e x y => by
    refine (h2 Ω e (Sum.elim x y)).trans (iff_of_eq (congrArg (· ∈ C) (PrimeSpectrum.ext ?_)))
    refine Eq.trans (congrArg RingHom.ker (ringHom_ext (fun a => by simp [ψ]) ?_))
      (RingHom.comap_ker _ _).symm
    rintro (i | i) <;> simp [ψ]
  refine ⟨_, PrimeSpectrum.isConstructible_comap_image (f := MvPolynomial.C)
    (RingHom.finitePresentation_algebraMap.2 inferInstance) h3, fun Ω _ _ e x =>
    ⟨fun ⟨y, hy⟩ => ⟨_, (key Ω e x y).1 hy, PrimeSpectrum.ext ?_⟩, fun ⟨q, hq, e⟩ =>
      (prime_comap_of_polynomial_specialization _ h3 hq e).imp fun y => (key Ω _ x y).2⟩⟩
  exact (RingHom.comap_ker _ _).trans (congrArg RingHom.ker (eval₂Hom_comp_C _ _))

theorem matrix_abs_value.all [Finite κ]
    {P : ∀ (Ω : Type) [Field Ω], (A →+* Ω) → (ι → Ω) → (κ → Ω) → Prop}
    (h : matrix_abs_value fun Ω _ e (x : ι ⊕ κ → Ω) => P Ω e (fun i => x (.inl i)) fun i => x (.inr i)) :
    matrix_abs_value fun Ω _ e x => ∀ y, P Ω e x y := by
  exact (matrix_abs_value.ex (P := fun Ω _ e x y => ¬ P Ω e x y) h.prime_power_window_not).prime_power_window_not.congr fun _ _ _ _ _ => by simp

theorem matrix_abs_value.matrix_abs_value_exists_1 {P : ∀ (Ω : Type) [Field Ω], (A →+* Ω) → (ι → Ω) → Ω → Prop}
    (h : matrix_abs_value fun Ω _ e (x : Option ι → Ω) => P Ω e (fun i => x (some i)) (x none)) :
    matrix_abs_value fun Ω _ e x => ∃ y, P Ω e x y := by
  exact (matrix_abs_value.ex (κ := Unit) (P := fun Ω _ e x y => P Ω e x (y ()))
    (h.exists_integral_reindexing fun o => o.elim (Sum.inr ()) Sum.inl)).congr fun _ _ _ _ _ =>
      ⟨fun ⟨_, hy⟩ => ⟨_, hy⟩, fun ⟨y, hy⟩ => ⟨fun _ => y, hy⟩⟩

theorem matrix_abs_value.matrix_condition_forall {P : ∀ (Ω : Type) [Field Ω], (A →+* Ω) → (ι → Ω) → Ω → Prop}
    (h : matrix_abs_value fun Ω _ e (x : Option ι → Ω) => P Ω e (fun i => x (some i)) (x none)) :
    matrix_abs_value fun Ω _ e x => ∀ y, P Ω e x y := by
  exact (matrix_abs_value.matrix_abs_value_exists_1 (P := fun Ω _ e x y => ¬ P Ω e x y) h.prime_power_window_not).prime_power_window_not.congr fun _ _ _ _ _ => by simp

theorem matrix_abs_value.derivation_conditions_exists {κ' : Type} [Finite κ] [Finite κ']
    {P : ∀ (Ω : Type) [Field Ω], (A →+* Ω) → (ι → Ω) → (κ → κ' → Ω) → Prop}
    (h : matrix_abs_value fun Ω _ e (x : ι ⊕ κ × κ' → Ω) =>
      P Ω e (fun i => x (.inl i)) fun i j => x (.inr (i, j))) :
    matrix_abs_value fun Ω _ e x => ∃ y, P Ω e x y := by
  exact (matrix_abs_value.ex (κ := κ × κ') (P := fun Ω _ e x y => P Ω e x fun i j => y (i, j)) h).congr
    fun _ _ _ _ _ => ⟨fun ⟨_, hy⟩ => ⟨_, hy⟩, fun ⟨y, hy⟩ => ⟨fun z => y z.1 z.2, hy⟩⟩

theorem matrix_abs_value.derivation_place_conditions_forall {κ' : Type} [Finite κ] [Finite κ']
    {P : ∀ (Ω : Type) [Field Ω], (A →+* Ω) → (ι → Ω) → (κ → κ' → Ω) → Prop}
    (h : matrix_abs_value fun Ω _ e (x : ι ⊕ κ × κ' → Ω) =>
      P Ω e (fun i => x (.inl i)) fun i j => x (.inr (i, j))) :
    matrix_abs_value fun Ω _ e x => ∀ y, P Ω e x y := by
  exact (matrix_abs_value.derivation_conditions_exists (P := fun Ω _ e x y => ¬ P Ω e x y) h.prime_power_window_not).prime_power_window_not.congr fun _ _ _ _ _ => by simp

theorem matrix_abs_value.exi_110 [Finite κ] (s t : κ → ι) :
    matrix_abs_value (fun _ _ _ x => (fun i => x (s i)) = fun i => x (t i) : Bou_100 A ι) := by
  exact (matrix_abs_value.derivation_place_forall fun i => matrix_abs_value.eq (X (s i)) (X (t i))).congr fun _ _ _ _ _ => by
    simp [funext_iff]

theorem matrix_abs_value.aut_100 [Finite κ] (s : κ → ι) :
    matrix_abs_value (fun _ _ _ x => (fun i => x (s i)) = 0 : Bou_100 A ι) := by
  exact (matrix_abs_value.derivation_place_forall fun i => matrix_abs_value.eq (X (s i)) 0).congr fun _ _ _ _ _ => by simp [funext_iff]

theorem matrix_abs_value.prime_ideal_matrix_lift {J : Type} [Finite J] {d : J → Type} (S : Finset (MvPolynomial (Σ j, d j) A))
    (t : ∀ j, d j → MvPolynomial ι A) :
    matrix_abs_value fun _ _ e x => satisfies_polynomial_system e S fun j i => eval₂ e x (t j i) := by
  refine matrix_abs_value.all (κ := J) (P := fun _ _ e x c => ∀ m ∈ S,
    eval₂ e (fun z => c z.1 * eval₂ e x (t z.1 z.2)) m = 0) ?_
  have k := fun m : S => (matrix_abs_value.eq m.1 0).subst (κ := ι ⊕ J) (RingHom.id A)
    fun z => X (.inr z.1) * rename .inl (t z.1 z.2)
  refine (matrix_abs_value.derivation_place_forall k).congr fun _ _ _ _ _ => ?_
  simp [eval₂_rename, Function.comp_def]

section
variable {Ω Ω' : Type} [Field Ω] [IsAlgClosed Ω] [Field Ω'] [IsAlgClosed Ω']

theorem matrix_abs_value.map (h : matrix_abs_value P) (f : Ω →+* Ω') (e : A →+* Ω) (x : ι → Ω) :
    P Ω' (f.comp e) (fun i => f (x i)) ↔ P Ω e x := by
  obtain ⟨C, -, h2⟩ := h
  refine (h2 _ _ _).trans ((iff_of_eq (congrArg (· ∈ C) (PrimeSpectrum.ext ?_))).trans
    (h2 _ _ _).symm)
  have : eval₂Hom (f.comp e) (fun i => f (x i)) = f.comp (eval₂Hom e x) :=
    ringHom_ext (fun a => by simp) fun i => by simp
  exact (congrArg RingHom.ker this).trans (RingHom.ker_comp_of_injective _ f.injective)

theorem matrix_abs_value.transfer {P : ∀ (Ω : Type) [Field Ω], (A →+* Ω) → Prop}
    (h : matrix_abs_value fun Ω _ e (_ : Empty → Ω) => P Ω e) {e : A →+* Ω} {e' : A →+* Ω'}
    (k : ∀ a, e a = 0 ↔ e' a = 0) : P Ω e ↔ P Ω' e' := by
  obtain ⟨C, -, h2⟩ := h
  refine (h2 _ _ Empty.elim).trans ((iff_of_eq (congrArg (· ∈ C) (PrimeSpectrum.ext
    (Ideal.ext fun s => ?_)))).trans (h2 _ _ Empty.elim).symm)
  obtain ⟨a, rfl⟩ := C_surjective Empty s
  simpa using k a

theorem matrix_abs_value.eventually_transfer_to_alg_closed_fields [Algebra.IsAlgebraic ℤ A] {P : ∀ (Ω : Type) [Field Ω], (A →+* Ω) → Prop}
    (h : matrix_abs_value fun Ω _ e (_ : Empty → Ω) => P Ω e) {e : A →+* Ω} (he : Function.Injective e)
    [CharZero Ω] (k : P Ω e) : ∃ M : ℕ, M ≠ 0 ∧ ∀ (Ω' : Type) [Field Ω'] [IsAlgClosed Ω']
      (e' : A →+* Ω'), (M : Ω') ≠ 0 → P Ω' e' := by
  obtain ⟨C, h1, h2⟩ := h
  obtain ⟨S, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.2 h1
  obtain ⟨c, hc, c1, c2⟩ := (kernel_mem_iff_vanishing _ S).1 ((h2 _ _ Empty.elim).1 k)
  have : IsDomain A := Function.Injective.isDomain e he
  obtain ⟨a, ha⟩ := C_surjective Empty c.f
  obtain ⟨r, tendsto_inv_pow_at_top_zero, b, hb⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) a).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero fun e => c2 (by simp [← ha, e]))
  refine ⟨r.natAbs, Int.natAbs_ne_zero.2 tendsto_inv_pow_at_top_zero, fun Ω' _ _ e' hM => (h2 _ _ Empty.elim).2
    ((kernel_mem_iff_vanishing _ S).2 ⟨c, hc, fun i => ?_, fun h0 => hM ?_⟩)⟩
  · obtain ⟨u, hu⟩ := C_surjective Empty (c.g i)
    have := c1 i
    rw [← hu, eval₂Hom_C, map_eq_zero_iff _ he] at this
    rw [← hu, this, map_zero, map_zero]
  · rw [← ha, eval₂Hom_C] at h0
    have := congrArg e' hb
    rw [map_mul, h0, zero_mul, eq_intCast, map_intCast] at this
    rw [Nat.cast_natAbs]
    rcases abs_choice r with h | h <;> simp [h, this]

theorem matrix_abs_value.induction (h : matrix_abs_value P) (e : A →+* Ω) {T : Set (ι → Ω) → Prop}
    (h₀ : ∀ s : MvPolynomial ι A, T {x | eval₂ e x s = 0}) (h₁ : ∀ X, T X → T Xᶜ)
    (h₂ : ∀ X Y, T X → T Y → T (X ∪ Y)) : T {x | P Ω e x} := by
  classical
  obtain ⟨C, h1, h2⟩ := h
  obtain ⟨S, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.2 h1
  have u : ∀ {α : Type} (s : Finset α) (X : α → Set (ι → Ω)), (∀ a, T (X a)) → T (⋃ a ∈ s, X a) :=
    fun s X hX => by
      induction s using Finset.induction_on with
      | empty => simpa using h₀ 1
      | insert a s _ ih => rw [Finset.set_biUnion_insert]; exact h₂ _ _ (hX a) ih
  convert u S _ fun c => h₁ _ (h₂ _ _ (u Finset.univ _ fun i => h₁ _ (h₀ (c.g i))) (h₀ c.f))
  ext x
  simp [h2, kernel_mem_iff_vanishing, and_left_comm]

end

macro "defn" : tactic => `(tactic| repeat' first
  | assumption | exact matrix_abs_value.const _ | exact matrix_abs_value.exi_110 _ _ | exact matrix_abs_value.aut_100 _
  | refine matrix_abs_value.prime_power_window_not ?_ | refine matrix_abs_value.eve_100 ?_ ?_ | refine matrix_abs_value.lattice_spanning_witness_of_partition ?_ ?_ | refine matrix_abs_value.iff ?_ ?_
  | refine matrix_abs_value.projective_point_condition_mono ?_ ?_ | refine matrix_abs_value.matrix_condition_forall ?_ | refine matrix_abs_value.matrix_abs_value_exists_1 ?_ | refine matrix_abs_value.derivation_place_conditions_forall ?_
  | refine matrix_abs_value.derivation_conditions_exists ?_ | refine matrix_abs_value.all ?_ | refine matrix_abs_value.ex ?_
  | refine matrix_abs_value.derivation_place_forall fun _ => ?_ | refine matrix_abs_value.derivation_place_conditions_exists fun _ => ?_)

example : matrix_abs_value (fun Ω _ _ x => ∀ y : Fin 2 → Ω, y ≠ 0 → ∃ z : Fin 2 → Ω, ∀ i : Fin 3,
    z = y ∨ (fun j => x j) = z ∧ i = 0 : Bou_100 A (Fin 2)) := by
  defn

theorem eval_two_hom_option_eq_eval_map {Ω : Type} [Field Ω] (e : A →+* Ω) (x : ι → Ω) (y : Ω)
    (s : MvPolynomial (Option ι) A) : eval₂Hom e (fun o => o.elim y x) s =
      ((optionEquivLeft A ι s).map (eval₂Hom e x)).eval y := by
  induction s using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.map_add, Polynomial.eval_add]
  | mul_X p n hp =>
    simp only [map_mul, hp, Polynomial.map_mul, Polynomial.eval_mul]
    cases n <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

open PrimeSpectrum Topology

theorem constructible_is_clopen {X : Type} [TopologicalSpace X] [CompactSpace X] {C : Set X}
    (h : IsConstructible C) : @IsClopen X (constructibleTopology X) C := by
  induction h using IsConstructible.empty_union_induction with
  | open_retrocompact U hU hr =>
    have hc : IsCompact U := by simpa using hr isCompact_univ isOpen_univ
    have h1 := hc.isOpen_constructibleTopology_of_isOpen hU
    have h2 := IsCompact.isOpen_constructibleTopology_of_isClosed (s := Uᶜ) (by simpa using hc)
      hU.isClosed_compl
    exact ⟨@IsClosed.mk _ (constructibleTopology X) _ h2, h1⟩
  | union s hs t ht h1 h2 => exact @IsClopen.union _ (constructibleTopology X) _ _ h1 h2
  | compl s hs h1 => exact @IsClopen.compl _ (constructibleTopology X) _ h1

theorem exists_finite_constructible_subcover {R α : Type} [CommRing R] {C : Set (PrimeSpectrum R)} (h : IsConstructible C)
    {U : α → Set (PrimeSpectrum R)} (hU : ∀ a, IsConstructible (U a)) (k : C ⊆ ⋃ a, U a) :
    ∃ S : Finset α, C ⊆ ⋃ a ∈ S, U a := by
  have c : @CompactSpace (PrimeSpectrum R) (constructibleTopology _) :=
    @Function.Surjective.compactSpace (WithConstructibleTopology (PrimeSpectrum R)) _ _
      (constructibleTopology _) _ (WithTopology.continuous_ofTopology _) _
      (WithTopology.ofTopology_surjective _)
  have h1 := constructible_is_clopen h
  have h2 := fun a => constructible_is_clopen (hU a)
  let _ := constructibleTopology (PrimeSpectrum R)
  exact h1.isClosed.isCompact.elim_finite_subcover U (fun a => (h2 a).isOpen) k

end ind_102.K
