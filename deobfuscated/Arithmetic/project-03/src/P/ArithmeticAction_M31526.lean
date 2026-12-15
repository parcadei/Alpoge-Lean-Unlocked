import P.ExistsComplexLatticeRealization_M71681

noncomputable section

namespace w_arith.AbelianHeights_1.WeierstrassModelHeights

open Function

namespace valuation_stabilizer_condition_holds

variable {k : Type} [Field k]

lemma torsion_action_of_projective_commutation {s : Set (field_extension_type k)} {g : field_extension_type k ≃ₐ[k] field_extension_type k} (hg : g ∈ pointwise_stabilizer_1 s) :
    g (exists_complex_lattice_realization k) = exists_complex_lattice_realization k ∧ (∀ x ∈ s, g x = x) ∧ ∀ x, IsAlgebraic k x → g x = x := by
  simp only [pointwise_stabilizer_1, mem_fixingSubgroup_iff, AlgEquiv.smul_def] at hg
  exact ⟨hg _ (Or.inl (Set.mem_insert _ _)), fun x hx => hg x (Or.inl (Set.mem_insert_of_mem _ hx)),
    fun x hx => hg x (Or.inr hx)⟩

lemma fixed_of_mem_adjoin {u : field_extension_type k} {g : field_extension_type k ≃ₐ[k] field_extension_type k} (hu : g u = u)
    (a : Algebra.adjoin k {u}) : g a = a := by
  have h : Algebra.adjoin k {u} ≤
      AlgHom.equalizer (g : field_extension_type k →ₐ[k] field_extension_type k) (AlgHom.id k _) :=
    Algebra.adjoin_le (by simpa using hu)
  exact h a.2

lemma tensor_map_of_pure_tensor_formula {u : field_extension_type k} {g : field_extension_type k ≃ₐ[k] field_extension_type k} (hu : g u = u) {x : field_extension_type k}
    (hx : x ∈ finite_place_subring u) : g x ∈ finite_place_subring u := by
  let g' : field_extension_type k →ₐ[Algebra.adjoin k {u}] field_extension_type k :=
    { (g : field_extension_type k →+* field_extension_type k) with commutes' := fun a => fixed_of_mem_adjoin hu a }
  exact (show IsIntegral _ x from hx).map g'

lemma fixed_of_generator_fixed {u : field_extension_type k} (hu : u = exists_complex_lattice_realization k ∨ u = (exists_complex_lattice_realization k)⁻¹) {g : field_extension_type k ≃ₐ[k] field_extension_type k}
    (ht : g (exists_complex_lattice_realization k) = exists_complex_lattice_realization k) : g u = u := by
  rcases hu with rfl | rfl <;> simp [ht, map_inv₀]

lemma stabilizer_of_valuation_ideal {u : field_extension_type k} (P : Ideal (finite_place_subring u)) [P.IsMaximal]
    {O : ValuationSubring (field_extension_type k)}
    (hO : (∀ x, x ∈ O ↔ ∃ a b : finite_place_subring u, b ∉ P ∧ x * b = a) ∧
      ∀ x : finite_place_subring u, x.1 ∈ O.nonunits ↔ x ∈ P)
    {g : field_extension_type k ≃ₐ[k] field_extension_type k} (hg : ∀ x ∈ finite_place_subring u, g x ∈ finite_place_subring u)
    (h_loc_5630 : ∀ x : finite_place_subring u, (⟨g x, hg x x.2⟩ : finite_place_subring u) - x ∈ P) : congruent_mod_valuation O g id := by
  have hunit : ∀ c : finite_place_subring u, c ∉ P → O.valuation c.1 = 1 := by
    intro c hc
    have h1 : c.1 ∈ O := (hO.1 _).mpr
      ⟨c, 1, fun h => (Ideal.IsMaximal.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr h), mul_one _⟩
    exact le_antisymm ((O.valuation_le_one_iff _).mpr h1)
      (not_lt.mp fun h => hc ((hO.2 c).mp ((O.mem_nonunits_iff).mpr h)))
  intro x hx
  obtain ⟨a, b, hb, hxb⟩ := (hO.1 x).mp hx
  set ga : finite_place_subring u := ⟨g a, hg a a.2⟩ with hga
  set gb : finite_place_subring u := ⟨g b, hg b b.2⟩ with h_loc_208
  have hgb : gb ∉ P := fun h => hb (by
    have := P.sub_mem h (h_loc_5630 b); rwa [sub_sub_cancel] at this)
  have hgx : g x * gb.1 = ga.1 := by simp only [ga, gb, ← hxb, map_mul]
  refine ⟨(hO.1 _).mpr ⟨ga, gb, hgb, hgx⟩, hx, ?_⟩
  have hw : ga * b - a * gb ∈ P := by
    have : ga * b - a * gb = (ga - a) * b - a * (gb - b) := by ring
    rw [this]; exact P.sub_mem (P.mul_mem_right _ (h_loc_5630 a)) (P.mul_mem_left _ (h_loc_5630 b))
  have wed_100 := (O.mem_nonunits_iff).mp ((hO.2 _).mpr hw)
  have height_bound_prod : (g x - id x) * (gb * b : finite_place_subring u).1 = (ga * b - a * gb : finite_place_subring u).1 := by
    show (g x - x) * (gb.1 * b.1) = ga.1 * b.1 - a.1 * gb.1
    linear_combination b.1 * hgx - gb.1 * hxb
  have h_ne_zero_1195 : gb * b ∉ P := fun h =>
    (Ideal.IsPrime.mem_or_mem (Ideal.IsMaximal.isPrime ‹_›) h).elim hgb hb
  rw [O.mem_nonunits_iff]
  rw [← height_bound_prod, map_mul, hunit _ h_ne_zero_1195, mul_one] at wed_100
  exact wed_100


variable {p : ℕ} {s : Set (field_extension_type k)}

abbrev exists_bounded_conjugate_fields (χ : pointwise_stabilizer_1 s →* Multiplicative (ZMod p)) : IntermediateField k (field_extension_type k) :=
  IntermediateField.fixedField (χ.ker.map (pointwise_stabilizer_1 s).subtype)

lemma mem_fixed_field_iff_fixed_by_ker {χ : pointwise_stabilizer_1 s →* Multiplicative (ZMod p)} {x : field_extension_type k} :
    x ∈ exists_bounded_conjugate_fields χ ↔ ∀ n : pointwise_stabilizer_1 s, χ n = 1 → n.1 x = x := by
  simp only [exists_bounded_conjugate_fields, IntermediateField.mem_fixedField_iff, Subgroup.mem_map, MonoidHom.mem_ker]
  constructor
  · intro h n hn; exact h _ ⟨n, hn, rfl⟩
  · rintro h _ ⟨n, hn, rfl⟩; exact h n hn

lemma mem_fixed_field_of_stabilizer {χ : pointwise_stabilizer_1 s →* Multiplicative (ZMod p)} {x : field_extension_type k}
    (h : ∀ g : pointwise_stabilizer_1 s, g.1 x = x) : x ∈ exists_bounded_conjugate_fields χ :=
  mem_fixed_field_iff_fixed_by_ker.mpr fun n _ => h n

lemma fixes_rat_func (g : pointwise_stabilizer_1 s) (r : RatFunc k) :
    g.1 (algebraMap (RatFunc k) (field_extension_type k) r) = algebraMap (RatFunc k) (field_extension_type k) r := by
  let φ : Polynomial k →ₐ[k] field_extension_type k := (IsScalarTower.toAlgHom k (RatFunc k) (field_extension_type k)).comp
    (IsScalarTower.toAlgHom k (Polynomial k) (RatFunc k))
  have hφ : (g.1 : field_extension_type k →ₐ[k] field_extension_type k).comp φ = φ := by
    apply Polynomial.algHom_ext
    have := (torsion_action_of_projective_commutation g.2).1
    simpa [φ, exists_complex_lattice_realization, RatFunc.algebraMap_X] using this
  have hq : ∀ q : Polynomial k, g.1 (φ q) = φ q := fun q => AlgHom.congr_fun hφ q
  rw [← RatFunc.num_div_denom r, map_div₀, map_div₀]
  simp only [φ, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom'] at hq
  rw [hq, hq]

lemma galois_of_adjoin_eq_top [Fact p.Prime] [CharP k p] (χ : pointwise_stabilizer_1 s →* Multiplicative (ZMod p)) :
    IsGalois (exists_bounded_conjugate_fields χ) (field_extension_type k) := by
  have : CharP (field_extension_type k) p := charP_of_injective_algebraMap (algebraMap k (field_extension_type k)).injective p
  have : CharP (exists_bounded_conjugate_fields χ) p := charP_of_injective_algebraMap (algebraMap k (exists_bounded_conjugate_fields χ)).injective p
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h_loc_14232 : PerfectRing (exists_bounded_conjugate_fields χ) p := by
    refine PerfectRing.ofSurjective _ _ fun x => ?_
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : field_extension_type k) hp
    have hyL : y ∈ exists_bounded_conjugate_fields χ := mem_fixed_field_iff_fixed_by_ker.mpr fun n hn => by
      apply frobenius_inj (field_extension_type k) p
      rw [frobenius_def, frobenius_def, ← map_pow, hy]
      exact mem_fixed_field_iff_fixed_by_ker.mp x.2 n hn
    exact ⟨⟨y, hyL⟩, Subtype.ext (by simpa [frobenius_def] using hy)⟩
  have : PerfectField (exists_bounded_conjugate_fields χ) := PerfectRing.toPerfectField _ p
  have halg : Algebra.IsAlgebraic (exists_bounded_conjugate_fields χ) (field_extension_type k) := by
    constructor
    intro x
    obtain ⟨f, eq_zero_of_rat_mul_integral, hf⟩ := (Algebra.IsAlgebraic.isAlgebraic x : IsAlgebraic (RatFunc k) x)
    let φ : RatFunc k →+* exists_bounded_conjugate_fields χ := (algebraMap (RatFunc k) (field_extension_type k)).codRestrict (exists_bounded_conjugate_fields χ)
      (fun r => mem_fixed_field_of_stabilizer fun g => fixes_rat_func g r)
    refine ⟨f.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr eq_zero_of_rat_mul_integral, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hf
  have : IsAlgClosure (exists_bounded_conjugate_fields χ) (field_extension_type k) := ⟨inferInstance, halg⟩
  exact isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

def toG {χ : pointwise_stabilizer_1 s →* Multiplicative (ZMod p)} :
    (field_extension_type k ≃ₐ[exists_bounded_conjugate_fields χ] field_extension_type k) →* pointwise_stabilizer_1 s where
  toFun σ := ⟨σ.restrictScalars k, by
    simp only [pointwise_stabilizer_1, mem_fixingSubgroup_iff, AlgEquiv.smul_def]
    intro x hx
    have hxL : x ∈ exists_bounded_conjugate_fields χ := mem_fixed_field_of_stabilizer fun g => by
      rcases hx with hx | hx
      · rcases Set.mem_insert_iff.mp hx with rfl | hx
        · exact (torsion_action_of_projective_commutation g.2).1
        · exact (torsion_action_of_projective_commutation g.2).2.1 x hx
      · exact (torsion_action_of_projective_commutation g.2).2.2 x hx
    exact σ.commutes ⟨x, hxL⟩⟩
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

lemma exists_kernel_representative [Fact p.Prime] [CharP k p] {χ : pointwise_stabilizer_1 s →* Multiplicative (ZMod p)}
    (hunr : valuation_subfield_element_condition χ) (σ : field_extension_type k ≃ₐ[exists_bounded_conjugate_fields χ] field_extension_type k) :
    ∃ n : pointwise_stabilizer_1 s, χ n = 1 ∧ ∀ x, n.1 x = σ x := by
  have := galois_of_adjoin_eq_top χ
  obtain ⟨s', h_arg_10475, hs'⟩ := hunr.1
  let N' : Subgroup (field_extension_type k ≃ₐ[exists_bounded_conjugate_fields χ] field_extension_type k) := (χ.comp toG).ker
  have hfin : FiniteDimensional (exists_bounded_conjugate_fields χ) (IntermediateField.adjoin (exists_bounded_conjugate_fields χ) s') := by
    have : Finite s' := h_arg_10475.to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hle : (IntermediateField.adjoin (exists_bounded_conjugate_fields χ) s').fixingSubgroup ≤ N' := by
    intro τ hτ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hτ
    simp only [N', MonoidHom.mem_ker, MonoidHom.comp_apply]
    exact hs' _ fun x hx => hτ x (IntermediateField.subset_adjoin _ _ hx)
  have hopen : IsOpen (N' : Set (field_extension_type k ≃ₐ[exists_bounded_conjugate_fields χ] field_extension_type k)) :=
    Subgroup.isOpen_mono hle (IntermediateField.fixingSubgroup_isOpen _)
  have hclosed : IsClosed (N' : Set (field_extension_type k ≃ₐ[exists_bounded_conjugate_fields χ] field_extension_type k)) :=
    Subgroup.isClosed_of_isOpen N' hopen
  have hfix : (IntermediateField.fixedField N').fixingSubgroup = N' :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨N', hclosed⟩
  have hbot : IntermediateField.fixedField N' = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    have hxL : x ∈ exists_bounded_conjugate_fields χ := mem_fixed_field_iff_fixed_by_ker.mpr fun n hn => by
      let h_loc_3375 : field_extension_type k ≃ₐ[exists_bounded_conjugate_fields χ] field_extension_type k :=
        AlgEquiv.ofRingEquiv (f := n.1.toRingEquiv) (fun c => mem_fixed_field_iff_fixed_by_ker.mp c.2 n hn)
      have e : toG h_loc_3375 = n := Subtype.ext (AlgEquiv.ext fun _ => rfl)
      have : h_loc_3375 ∈ N' := by
        simp only [N', MonoidHom.mem_ker, MonoidHom.comp_apply, e, hn]
      exact hx h_loc_3375 this
    exact IntermediateField.mem_bot.mpr ⟨⟨x, hxL⟩, rfl⟩
  rw [hbot, IntermediateField.fixingSubgroup_bot] at hfix
  have hσ : σ ∈ N' := hfix ▸ Subgroup.mem_top σ
  exact ⟨toG σ, hσ, fun x => rfl⟩

def exists_alg_equiv_of_fixed_values (τ : pointwise_stabilizer_1 s) (z : field_extension_type k) (a : ZMod p) : field_extension_type k := (τ ^ a.val : pointwise_stabilizer_1 s).1 z

lemma arithmeticAction_1 [Fact p.Prime] {χ : pointwise_stabilizer_1 s →* Multiplicative (ZMod p)} {τ : pointwise_stabilizer_1 s}
    (hτ : χ τ = Multiplicative.ofAdd 1) {z : field_extension_type k} (hz : z ∈ exists_bounded_conjugate_fields χ) (g : pointwise_stabilizer_1 s) :
    g.1 z = exists_alg_equiv_of_fixed_values τ z (Multiplicative.toAdd (χ g)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set v := (Multiplicative.toAdd (χ g)).val
  have wed_100 : χ (τ ^ v) = χ g := by
    rw [map_pow, hτ, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]; rfl
  have hn : χ ((τ ^ v)⁻¹ * g) = 1 := by rw [map_mul, map_inv, wed_100, inv_mul_cancel]
  have h1 := mem_fixed_field_iff_fixed_by_ker.mp hz _ hn
  have : g = τ ^ v * ((τ ^ v)⁻¹ * g) := by group
  conv_lhs => rw [this]
  rw [Subgroup.coe_mul, AlgEquiv.mul_apply, h1]; rfl

lemma stabilizer_action_on_orbit [Fact p.Prime] {χ : pointwise_stabilizer_1 s →* Multiplicative (ZMod p)} {τ : pointwise_stabilizer_1 s}
    (hτ : χ τ = Multiplicative.ofAdd 1) {z : field_extension_type k} (hz : z ∈ exists_bounded_conjugate_fields χ) (g : pointwise_stabilizer_1 s)
    (a : ZMod p) : g.1 (exists_alg_equiv_of_fixed_values τ z a) = exists_alg_equiv_of_fixed_values τ z (Multiplicative.toAdd (χ g) + a) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have := arithmeticAction_1 hτ hz (g * τ ^ a.val)
  rw [Subgroup.coe_mul, AlgEquiv.mul_apply] at this
  rw [exists_alg_equiv_of_fixed_values, this, map_mul, map_pow, hτ, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rfl

def residue_parameter_endomorphism {u : field_extension_type k} (hu : u = exists_complex_lattice_realization k ∨ u = (exists_complex_lattice_realization k)⁻¹) (τ : pointwise_stabilizer_1 s) (a : ZMod p) :
    finite_place_subring u →+* finite_place_subring u where
  toFun x := ⟨exists_alg_equiv_of_fixed_values τ x.1 a, tensor_map_of_pure_tensor_formula (fixed_of_generator_fixed hu (torsion_action_of_projective_commutation (τ ^ a.val).2).1) x.2⟩
  map_one' := Subtype.ext (by simp [exists_alg_equiv_of_fixed_values])
  map_mul' x y := Subtype.ext (by simp [exists_alg_equiv_of_fixed_values])
  map_zero' := Subtype.ext (by simp [exists_alg_equiv_of_fixed_values])
  map_add' x y := Subtype.ext (by simp [exists_alg_equiv_of_fixed_values])

def exi_104 (s : Set (field_extension_type k)) {u : field_extension_type k} (hu : u = exists_complex_lattice_realization k ∨ u = (exists_complex_lattice_realization k)⁻¹) :
    Subalgebra (Algebra.adjoin k {u}) (finite_place_subring u) where
  carrier := {x | ∀ g : pointwise_stabilizer_1 s, g.1 x.1 = x.1}
  mul_mem' {a b} ha hb g := by simp [ha g, hb g]
  add_mem' {a b} ha hb g := by simp [ha g, hb g]
  algebraMap_mem' a g := fixed_of_mem_adjoin (fixed_of_generator_fixed hu (torsion_action_of_projective_commutation g.2).1) a

def stabilizer_difference_ideal [Fact p.Prime] {u : field_extension_type k} (hu : u = exists_complex_lattice_realization k ∨ u = (exists_complex_lattice_realization k)⁻¹)
    (χ : pointwise_stabilizer_1 s →* Multiplicative (ZMod p))
    (τ : pointwise_stabilizer_1 s) : Ideal (exi_104 s hu) where
  carrier := {r | ∃ z : finite_place_subring u, z.1 ∈ exists_bounded_conjugate_fields χ ∧ ∑ b : ZMod p, residue_parameter_endomorphism hu τ b z = r.1}
  add_mem' := by
    rintro r r' ⟨z, hz, hr⟩ ⟨z', hz', hr'⟩
    refine ⟨z + z', add_mem hz hz', ?_⟩
    show _ = r.1 + r'.1
    rw [← hr, ← hr', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => RingHom.map_add _ _ _
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  smul_mem' := by
    rintro c r ⟨z, hz, hr⟩
    refine ⟨c.1 * z, mul_mem (mem_fixed_field_of_stabilizer c.2) hz, ?_⟩
    have hc : ∀ b : ZMod p, residue_parameter_endomorphism hu τ b c.1 = c.1 := fun b => Subtype.ext (c.2 _)
    show _ = c.1 * r.1
    rw [← hr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [RingHom.map_mul, hc]

lemma torsion_character_constraint (hconj : TorsionPhasePermutation) (hloc : valuation_subring_localization_spec) [Fact p.Prime] [CharP k p]
    {χ : pointwise_stabilizer_1 s →* Multiplicative (ZMod p)} {u : field_extension_type k} (hu : u = exists_complex_lattice_realization k ∨ u = (exists_complex_lattice_realization k)⁻¹)
    (hunr : valuation_subfield_element_condition χ) {τ : pointwise_stabilizer_1 s} (hτ : χ τ = Multiplicative.ofAdd 1)
    (P : Ideal (finite_place_subring u)) [P.IsMaximal]
    (hP : ∀ z : finite_place_subring u, z.1 ∈ exists_bounded_conjugate_fields χ → ∑ b : ZMod p, residue_parameter_endomorphism hu τ b z ∈ P) : False := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨hres, O, hO⟩ := hloc k u P hu inferInstance
  have h_loc_19559 : ∀ g : field_extension_type k ≃ₐ[k] field_extension_type k, g ∈ pointwise_stabilizer_1 s → ∀ x ∈ finite_place_subring u,
      g x ∈ finite_place_subring u := fun g hg x hx => tensor_map_of_pure_tensor_formula (fixed_of_generator_fixed hu (torsion_action_of_projective_commutation hg).1) hx
  have h1P : (1 : finite_place_subring u) ∉ P := fun h =>
    (Ideal.IsMaximal.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr h)
  by_cases hA : ∃ a : ZMod p, a ≠ 0 ∧ ∀ x : finite_place_subring u, x.1 ∈ exists_bounded_conjugate_fields χ → residue_parameter_endomorphism hu τ a x - x ∈ P
  · obtain ⟨a, ha0, hA⟩ := hA
    have := galois_of_adjoin_eq_top (s := s) χ
    let ι : (finite_place_subring u).toSubring →+* finite_place_subring u :=
      { toFun := fun x => ⟨x.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    let _ : Field (finite_place_subring u ⧸ P) := Ideal.Quotient.field P
    let e : (finite_place_subring u).toSubring →+* finite_place_subring u ⧸ P := (Ideal.Quotient.mk P).comp ι
    let e' : (finite_place_subring u).toSubring →+* finite_place_subring u ⧸ P :=
      (Ideal.Quotient.mk P).comp ((residue_parameter_endomorphism hu τ a).comp ι)
    have h_loc_8305 : exists_complex_lattice_realization k ∈ exists_bounded_conjugate_fields χ := mem_fixed_field_of_stabilizer fun g => (torsion_action_of_projective_commutation g.2).1
    have hh : ∀ σ : field_extension_type k ≃ₐ[exists_bounded_conjugate_fields χ] field_extension_type k, ∀ x ∈ (finite_place_subring u).toSubring,
        σ x ∈ (finite_place_subring u).toSubring :=
      fun σ x hx => tensor_map_of_pure_tensor_formula (g := σ.restrictScalars k) (fixed_of_generator_fixed hu (σ.commutes ⟨exists_complex_lattice_realization k, h_loc_8305⟩)) hx
    obtain ⟨σ, hσ⟩ := hconj (exists_bounded_conjugate_fields χ) (field_extension_type k) (finite_place_subring u ⧸ P) (finite_place_subring u).toSubring hh e e' (by
      intro x c hxc
      have hxL : x.1 ∈ exists_bounded_conjugate_fields χ := by rw [hxc]; exact c.2
      refine Ideal.Quotient.eq.mpr ?_
      have := P.neg_mem (hA (ι x) hxL)
      rwa [neg_sub] at this)
    obtain ⟨n, hn1, h_le_508⟩ := exists_kernel_representative hunr σ
    obtain ⟨ρ, hρ⟩ : ∃ ρ : pointwise_stabilizer_1 s, ρ = τ ^ a.val * n⁻¹ := ⟨_, rfl⟩
    have h_mem_1920 := h_loc_19559 ρ.1 ρ.2
    have h_loc_654 : ∀ x : finite_place_subring u, (⟨ρ.1 x, h_mem_1920 x x.2⟩ : finite_place_subring u) - x ∈ P := by
      intro x
      have hx' : (n⁻¹ : pointwise_stabilizer_1 s).1 x.1 ∈ finite_place_subring u := h_loc_19559 _ (n⁻¹).2 _ x.2
      have h1 := Ideal.Quotient.eq.mp (hσ ⟨_, hx'⟩)
      have e1 : residue_parameter_endomorphism hu τ a (ι ⟨_, hx'⟩) = ⟨ρ.1 x, h_mem_1920 x x.2⟩ :=
        Subtype.ext (by simp only [residue_parameter_endomorphism, exists_alg_equiv_of_fixed_values, ι, hρ, Subgroup.coe_mul, AlgEquiv.mul_apply]; rfl)
      have e2 : ι ⟨σ ((n⁻¹ : pointwise_stabilizer_1 s).1 x.1), hh σ _ hx'⟩ = x := Subtype.ext (by
        show σ _ = x.1
        rw [← h_le_508, Subgroup.coe_inv, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply])
      have h2 : residue_parameter_endomorphism hu τ a (ι ⟨_, hx'⟩) - ι ⟨σ ((n⁻¹ : pointwise_stabilizer_1 s).1 x.1), hh σ _ hx'⟩ ∈ P := h1
      rwa [e1, e2] at h2
    have hcong := stabilizer_of_valuation_ideal P hO (g := ρ.1) h_mem_1920 h_loc_654
    have root_pairing_integrality : ∀ c : k, algebraMap k (field_extension_type k) c ∈ finite_place_subring u := fun c =>
      isIntegral_algebraMap (R := Algebra.adjoin k {u})
        (x := ⟨algebraMap k _ c, (Algebra.adjoin k {u}).algebraMap_mem c⟩)
    have hc : ∀ c : k, algebraMap k (field_extension_type k) c ∈ O := fun c =>
      (hO.1 _).mpr ⟨⟨algebraMap k _ c, root_pairing_integrality c⟩, 1, h1P, by simp⟩
    have h := hunr.2 ρ O hc hcong
    apply ha0
    rw [hρ, map_mul, map_inv, hn1, inv_one, mul_one, map_pow, hτ, ← ofAdd_nsmul, nsmul_eq_mul,
      mul_one, ZMod.natCast_zmod_val] at h
    simpa using h
  · have hB : ∀ a : ZMod p, ∃ x : finite_place_subring u, x.1 ∈ exists_bounded_conjugate_fields χ ∧ (a ≠ 0 → residue_parameter_endomorphism hu τ a x - x ∉ P) := by
      intro a
      by_cases ha : a = 0
      · exact ⟨1, one_mem _, fun h => (h ha).elim⟩
      · by_contra eva_108
        exact hA ⟨a, ha, fun x hx => by by_contra h; exact eva_108 ⟨x, hx, fun _ => h⟩⟩
    choose x hxL hxP using hB
    choose c h_loc_20285 h_loc_21733 using fun a => hres (residue_parameter_endomorphism hu τ a (x a))
    obtain ⟨z, hz⟩ : ∃ z : finite_place_subring u, z = ∏ a ∈ Finset.univ.erase (0 : ZMod p), (x a - c a) :=
      ⟨_, rfl⟩
    have h_loc_851 : ∀ a b : ZMod p, residue_parameter_endomorphism hu τ b (c a) = c a := fun a b =>
      Subtype.ext ((torsion_action_of_projective_commutation (τ ^ b.val).2).2.2 _ (h_loc_20285 a))
    have extension_size_le : ∀ a, (c a).1 ∈ exists_bounded_conjugate_fields χ := fun a => mem_fixed_field_of_stabilizer fun g => (torsion_action_of_projective_commutation g.2).2.2 _ (h_loc_20285 a)
    have h_mem_2075 : z.1 ∈ exists_bounded_conjugate_fields χ := by
      have coordinate_height_bound_one : z.1 = ∏ a ∈ Finset.univ.erase (0 : ZMod p), ((x a).1 - (c a).1) := by
        rw [hz]; exact map_prod (finite_place_subring u).val (fun a => x a - c a) _
      rw [coordinate_height_bound_one]
      exact prod_mem fun a _ => sub_mem (hxL a) (extension_size_le a)
    have hsum := hP z h_mem_2075
    have h_loc_5629 : ∀ b ∈ Finset.univ.erase (0 : ZMod p), residue_parameter_endomorphism hu τ b z ∈ P := by
      intro b hb
      have ht : residue_parameter_endomorphism hu τ b z = ∏ a ∈ Finset.univ.erase (0 : ZMod p), (residue_parameter_endomorphism hu τ b (x a) - c a) := by
        rw [hz]
        exact (map_prod (residue_parameter_endomorphism hu τ b).toMonoidHom _ _).trans
          (Finset.prod_congr rfl fun a _ => by
            show residue_parameter_endomorphism hu τ b (x a - c a) = _
            rw [RingHom.map_sub, h_loc_851])
      rw [ht, ← Finset.mul_prod_erase _ _ hb]
      exact P.mul_mem_right _ (h_loc_21733 b)
    have h0 : residue_parameter_endomorphism hu τ 0 z = z := Subtype.ext (by
      show (τ ^ (0 : ZMod p).val : pointwise_stabilizer_1 s).1 z.1 = z.1
      rw [ZMod.val_zero, pow_zero]; rfl)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), h0] at hsum
    have h_loc_3506 : z ∈ P := by
      have := P.sub_mem hsum (Ideal.sum_mem _ h_loc_5629)
      rwa [add_sub_cancel_right] at this
    rw [hz] at h_loc_3506
    obtain ⟨a, ha, h_loc_18871⟩ := Ideal.IsPrime.prod_mem_iff.mp h_loc_3506
    apply hxP a (Finset.ne_of_mem_erase ha)
    have := P.sub_mem (h_loc_21733 a) h_loc_18871
    rwa [sub_sub_sub_cancel_right] at this

lemma exists_polynomial_for_separable_fibers (hconj : TorsionPhasePermutation) (hloc : valuation_subring_localization_spec) [Fact p.Prime] [CharP k p]
    {χ : pointwise_stabilizer_1 s →* Multiplicative (ZMod p)} {u : field_extension_type k} (hu : u = exists_complex_lattice_realization k ∨ u = (exists_complex_lattice_realization k)⁻¹)
    (hunr : valuation_subfield_element_condition χ) {τ : pointwise_stabilizer_1 s} (hτ : χ τ = Multiplicative.ofAdd 1) :
    ∃ z ∈ finite_place_subring u, z ∈ exists_bounded_conjugate_fields χ ∧ ∑ a : ZMod p, exists_alg_equiv_of_fixed_values τ z a = 1 := by
  by_contra eva_108
  have h1 : (1 : exi_104 s hu) ∉ stabilizer_difference_ideal hu χ τ := by
    intro h
    obtain ⟨z, hz, h⟩ : ∃ z : finite_place_subring u, z.1 ∈ exists_bounded_conjugate_fields χ ∧
        ∑ b : ZMod p, residue_parameter_endomorphism hu τ b z = (1 : exi_104 s hu).1 := h
    refine eva_108 ⟨z.1, z.2, hz, ?_⟩
    have := congrArg Subtype.val h
    simpa [residue_parameter_endomorphism] using this
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal _ ((Ideal.ne_top_iff_one _).mpr h1)
  have : Algebra.IsIntegral (exi_104 s hu) (finite_place_subring u) := by
    constructor; intro x
    obtain ⟨f, hf, hfx⟩ := Algebra.IsIntegral.isIntegral (R := Algebra.adjoin k {u}) x
    refine ⟨f.map (algebraMap (Algebra.adjoin k {u}) (exi_104 s hu)), hf.map _, ?_⟩
    rw [Polynomial.eval₂_map]; exact hfx
  obtain ⟨P, hP, h_loc_542⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral m
    (fun r hr => by
      have : (r : finite_place_subring u) = 0 := hr
      rw [show r = 0 from Subtype.ext this]; exact zero_mem _)
  refine torsion_character_constraint hconj hloc hu hunr hτ P fun z hz => ?_
  have hr : ∀ g : pointwise_stabilizer_1 s,
      g.1 (∑ b : ZMod p, residue_parameter_endomorphism hu τ b z).1 = (∑ b : ZMod p, residue_parameter_endomorphism hu τ b z).1 := by
    intro g
    have hs : (∑ b : ZMod p, residue_parameter_endomorphism hu τ b z).1 = ∑ b : ZMod p, exists_alg_equiv_of_fixed_values τ z.1 b := by
      rw [AddSubmonoidClass.coe_finsetSum]; rfl
    rw [hs, map_sum]
    simp only [stabilizer_action_on_orbit hτ hz]
    exact Fintype.sum_equiv (Equiv.addLeft _) _ _ (fun _ => rfl)
  have hmem : (⟨∑ b : ZMod p, residue_parameter_endomorphism hu τ b z, hr⟩ : exi_104 s hu) ∈ stabilizer_difference_ideal hu χ τ := ⟨z, hz, rfl⟩
  have := hIm hmem
  rw [← h_loc_542] at this
  exact this

lemma prime_specialization_of_uniformizer (hconj : TorsionPhasePermutation) (hloc : valuation_subring_localization_spec) [Fact p.Prime] [CharP k p]
    {χ : pointwise_stabilizer_1 s →* Multiplicative (ZMod p)} {u : field_extension_type k} (hu : u = exists_complex_lattice_realization k ∨ u = (exists_complex_lattice_realization k)⁻¹)
    (hunr : valuation_subfield_element_condition χ) :
    ∃ y ∈ finite_place_subring u, ∀ σ : pointwise_stabilizer_1 s, σ.1 y - y = ((χ σ).toAdd.val : ℕ) := by
  have : CharP (field_extension_type k) p := charP_of_injective_algebraMap (algebraMap k (field_extension_type k)).injective p
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  by_cases standard_coordinate_data : ∀ g, χ g = 1
  · exact ⟨0, zero_mem _, fun σ => by simp [standard_coordinate_data σ]⟩
  simp only [not_forall] at standard_coordinate_data
  obtain ⟨symmetric_shear_conjugation, hg0⟩ := standard_coordinate_data
  have ha : Multiplicative.toAdd (χ symmetric_shear_conjugation) ≠ 0 := fun h =>
    hg0 (by simpa using congrArg Multiplicative.ofAdd h)
  obtain ⟨τ, hτ⟩ : ∃ τ, χ τ = Multiplicative.ofAdd 1 := by
    refine ⟨symmetric_shear_conjugation ^ (Multiplicative.toAdd (χ symmetric_shear_conjugation))⁻¹.val, ?_⟩
    rw [map_pow]
    change Multiplicative.ofAdd
      ((Multiplicative.toAdd (χ symmetric_shear_conjugation))⁻¹.val • Multiplicative.toAdd (χ symmetric_shear_conjugation)) = _
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ ha]
  obtain ⟨z, h_mem_158, h_mem_2075, hT⟩ := exists_polynomial_for_separable_fibers hconj hloc hu hunr hτ
  let c : ZMod p →+* field_extension_type k := ZMod.castHom dvd_rfl (field_extension_type k)
  refine ⟨-∑ a : ZMod p, c a * exists_alg_equiv_of_fixed_values τ z a, ?_, fun σ => ?_⟩
  · refine neg_mem (Subalgebra.sum_mem _ fun a _ => Subalgebra.mul_mem _ ?_ ?_)
    · rw [ZMod.castHom_apply, ← ZMod.natCast_val]; exact Subalgebra.natCast_mem _ _
    · exact tensor_map_of_pure_tensor_formula (fixed_of_generator_fixed hu (torsion_action_of_projective_commutation (τ ^ a.val).2).1) h_mem_158
  · set j := Multiplicative.toAdd (χ σ)
    rw [map_neg, map_sum]
    simp only [map_mul, stabilizer_action_on_orbit hτ h_mem_2075]
    have hc : ∀ a, σ.1 (c a) = c a := fun a => by
      rw [ZMod.castHom_apply, ← ZMod.natCast_val, map_natCast]
    simp only [hc]
    have twisted_real_part_cosine_bound : ∑ a : ZMod p, c a * exists_alg_equiv_of_fixed_values τ z (j + a) = ∑ b : ZMod p, c (b - j) * exists_alg_equiv_of_fixed_values τ z b :=
      Fintype.sum_equiv (Equiv.addLeft j) _ _ (fun a => by simp)
    rw [twisted_real_part_cosine_bound, ZMod.natCast_val]
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hT]
    change _ = c j
    ring

end valuation_stabilizer_condition_holds

theorem valuation_stabilizer_condition_holds : valuation_stabilizer_condition := by
  intro hconj hloc k _ p _ _ s χ u hu hunr
  exact valuation_stabilizer_condition_holds.prime_specialization_of_uniformizer hconj hloc hu hunr

end w_arith.AbelianHeights_1.WeierstrassModelHeights
