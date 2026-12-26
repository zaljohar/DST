import DST.Axioms
import DST.Assign
import DST.Definable
import DST.Model
import DST.Hierarchy
import DST.Internal
import DST.Infinity
import DST.Types
import DST.Arith
import DST.Interp
import DST.Lower
import DST.Transfer
import DST.Stage
import DST.Upper
import DST.Strength

-- The main theorems and the axioms of Lean they depend on.
#print axioms DST.models_DST_iff
#print axioms DST.DST_isSatisfiable
#print axioms DST.DST_consistent
#print axioms DST.infinity_without_omega
#print axioms DST.infE_independent
#print axioms DST.dis_acyclic
#print axioms DST.exists_transitive_superset
#print axioms DST.not_edef_self
#print axioms DST.IsVSeq.representation
#print axioms DST.type_theory
#print axioms DST.TStr.IsPT.exists_add_mul
#print axioms DST.exists_dst_model
#print axioms DST.arithmetic
#print axioms DST.z4
#print axioms DST.all_types
#print axioms DST.inf_all_types
#print axioms DST.inf_all_consistent
