namespace m_bus_application_layer

def core.f32.F32.from_le_bytes (bytes : Array U8 4#usize) : Result Float32 :=
  ok (Float32.ofBits (Aeneas.Std.core.num.U32.from_le_bytes bytes).val.toUInt32)

def core.f32.F32.from_be_bytes (bytes : Array U8 4#usize) : Result Float32 :=
  ok (Float32.ofBits (Aeneas.Std.core.num.U32.from_be_bytes bytes).val.toUInt32)

def F64.Insts.CoreConvertFromF32.from (value : Float32) : Result Float := ok value.toFloat

end m_bus_application_layer
