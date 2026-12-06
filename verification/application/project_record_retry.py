from pathlib import Path
import sys

path = Path(sys.argv[1])
source = path.read_text()
iterator = source.index("impl<'a> Iterator for DataRecords<'a>")
start = source.index("    fn next(&mut self) -> Option<Self::Item> {", iterator)
end = source.index("\nimpl<'a> DataRecords", start)
method = source[start:end]
guard = "        while self.offset < self.data.len() {"
finish = "        }\n        None\n"
assert method.count(guard) == 1
assert method.count(finish) == 1
assert "self.next()" not in method
projected = method.replace(guard, "        if self.offset < self.data.len() {")
projected = projected.replace(finish, "            return self.next();\n" + finish)
path.write_text(source[:start] + projected + source[end:])
